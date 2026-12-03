import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-19037877553598949,-18357953355256130),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4, 12, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit

def boxR00LR : Box := [(4716158501352293,7074237752028440),(313035020527258482,313919300246262037),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨71328117157611008,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨729476880316928,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨71328117157611008,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨729476880316928,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (527,2525,20,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,11576418534770836),(-15062391996100099,-13598483966856393),(14403107524633539,15069044353181679),(-5439393586742557,-2719696793371279),(1056853599659541,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (527,2554,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨14823987284129792,[1, 8, 4, 5, 2, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38680872260393984,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1080291693252608,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨17472442800151552,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def boxR02LRL : Box := [(4716158501352293,7074237752028440),(314803579965265592,315687859684269147),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨14823987284129792,[1, 8, 4, 5, 2, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38680872260393984,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1080291693252608,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨17472442800151552,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit

def boxR02LRR : Box := [(7074237752028440,9432317002704587),(314803579965265592,315687859684269147),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 0 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(10763603109415485,12764087652374653),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(489867700396164,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨14823987284129792,[1, 8, 4, 5, 2, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38680872260393984,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1080291693252608,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨17472442800151552,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (527,2613,12,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,16600902333315183),(-5439393586742557,-2719696793371279),(6458161865649291,8609542936859224)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 8, 5, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (527,2613,24,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11820141817389081),(-14985242812467451,-14958332363542032),(15069044353181679,15072265327635175),(-5439393586742557,-4065020360682707),(4305441243766194,5038571778754702)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (527,2613,28,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17775076504707575),(10763603109415485,11436742094487717),(-16203557304239658,-14958332363542032),(14307251469012705,14890377548764638),(-4079545190056918,-2719696793371279),(1300323239546772,2152720621883097)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (527,2631,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11550818633336981),(-16318180760227671,-14958332363542032),(14294448996279986,15069044353181679),(-4079545190056918,-2719696793371279),(1159873621279626,2152720621883097)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (527,2631,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLRL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLRLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-14278408165199213),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLL : EfficientHigh.check ruleR07LLRLL boxR07LLRLL = true := by decide +kernel

theorem areaR07LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLL boxR07LLRLL).symm.trans geometryR07LLRLL) hit

def boxR07LLRLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLRLRL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLRL : EfficientHigh.check ruleR07LLRLRL boxR07LLRLRL = true := by decide +kernel

theorem areaR07LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLRL boxR07LLRLRL).symm.trans geometryR07LLRLRL) hit

def boxR07LLRLRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLRLRRL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLRLRRLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR07LLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLRRLL : EfficientHigh.check ruleR07LLRLRRLL boxR07LLRLRRLL = true := by decide +kernel

theorem areaR07LLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLRRLL boxR07LLRLRRLL).symm.trans geometryR07LLRLRRLL) hit

def boxR07LLRLRRLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR07LLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRLRRLR : EfficientHigh.check ruleR07LLRLRRLR boxR07LLRLRRLR = true := by decide +kernel

theorem areaR07LLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLRRLR boxR07LLRLRRLR).symm.trans geometryR07LLRLRRLR) hit

theorem areaR07LLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLRRL 8 hit with left | right
  · exact areaR07LLRLRRLL p w left
  · exact areaR07LLRLRRLR p w right

def boxR07LLRLRRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-14278408165199213,-13598483966856393),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LLRLRRR : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (1,3) (.branch (0,1) .done (.branch (0,0) (.branch (0,2) .done .done) .done)) .done)

theorem geometryR07LLRLRRR : EfficientHigh.check ruleR07LLRLRRR boxR07LLRLRRR = true := by decide +kernel

theorem areaR07LLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRLRRR boxR07LLRLRRR).symm.trans geometryR07LLRLRRR) hit

theorem areaR07LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLRR 3 hit with left | right
  · exact areaR07LLRLRRL p w left
  · exact areaR07LLRLRRR p w right

theorem areaR07LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRLR 6 hit with left | right
  · exact areaR07LLRLRL p w left
  · exact areaR07LLRLRR p w right

theorem areaR07LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLRL 5 hit with left | right
  · exact areaR07LLRLL p w left
  · exact areaR07LLRLR p w right

def boxR07LLRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07LLRR : EfficientHigh.check ruleR07LLRR boxR07LLRR = true := by decide +kernel

theorem areaR07LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRR boxR07LLRR).symm.trans geometryR07LLRR) hit

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLR 4 hit with left | right
  · exact areaR07LLRL p w left
  · exact areaR07LLRR p w right

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (527,2631,10,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08LLRL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRL : EfficientHigh.check ruleR08LLRL boxR08LLRL = true := by decide +kernel

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRL boxR08LLRL).symm.trans geometryR08LLRL) hit

def boxR08LLRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRR : EfficientHigh.check ruleR08LLRR boxR08LLRR = true := by decide +kernel

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRR boxR08LLRR).symm.trans geometryR08LLRR) hit

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 4 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (527,2631,11,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR09LLRL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LLRL : EfficientHigh.check ruleR09LLRL boxR09LLRL = true := by decide +kernel

theorem areaR09LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRL boxR09LLRL).symm.trans geometryR09LLRL) hit

def boxR09LLRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LLRR : EfficientHigh.check ruleR09LLRR boxR09LLRR = true := by decide +kernel

theorem areaR09LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLRR boxR09LLRR).symm.trans geometryR09LLRR) hit

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LLR 4 hit with left | right
  · exact areaR09LLRL p w left
  · exact areaR09LLRR p w right

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (527,2631,12,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR10LLRL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR10LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LLRL : EfficientHigh.check ruleR10LLRL boxR10LLRL = true := by decide +kernel

theorem areaR10LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRL boxR10LLRL).symm.trans geometryR10LLRL) hit

def boxR10LLRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315245719824767369),(0,3537118876014220),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR10LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LLRR : EfficientHigh.check ruleR10LLRR boxR10LLRR = true := by decide +kernel

theorem areaR10LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRR boxR10LLRR).symm.trans geometryR10LLRR) hit

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLR 4 hit with left | right
  · exact areaR10LLRL p w left
  · exact areaR10LLRR p w right

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(315245719824767369,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨43957786561621248,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7024392254195456,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2436869288072704,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨1091179452870656,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨17547366481167872,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (527,2631,20,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(0,3537118876014220),(-19037877553598949,-17678029156913310),(10763603109415485,12477338059780420),(-16318180760227671,-14958332363542032),(15069044353181679,15607224508652453),(-5439393586742557,-4079545190056918),(3116196226580768,4305441243766194)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (527,2632,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16560077382837054),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,15814560868009366),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,15814560868009366),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,15814560868009366),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(15069044353181679,15814560868009366),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨35975852911458048,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36081741126469888,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(15069044353181679,15814560868009366),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨35975852911458048,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36081741126469888,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15814560868009366,16560077382837054),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨35975852911458048,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36081741126469888,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (527,2632,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,11911995073661109),(-14555610216655411,-13598483966856393),(15069044353181679,15145223641598578),(-1359848396685640,0),(2152720621883097,3182795457870324)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨35975852911458048,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36081741126469888,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (527,2632,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12484154708176408),(-16318180760227671,-13598483966856393),(15069044353181679,15669934071015842),(-2719696793371279,-1359848396685640),(4305441243766194,5900866271632136)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (527,2632,7,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,3537118876014220),(-17678029156913310,-16318180760227671),(10763603109415485,11877449221927445),(-16318180760227671,-14958332363542032),(15069044353181679,16148079442013917),(-5439393586742557,-2719696793371279),(3269888589480204,4305441243766194)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (527,2648,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B006
