import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,16849541384998695),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (527,2927,11,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,7210208239648696)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨26982761491916032,[7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨45074832546011904,[2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (527,2927,12,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,16849541384998695),(-2719696793371279,0),(4305441243766194,8283181843670462)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (527,2927,15,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,16694856068453416),(-5439393586742557,-2719696793371279),(4305441243766194,7128512221832255)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (527,2927,17,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(12916323731298582,13510390315553293),(-10878787173485114,-10198862975142295),(15069044353181679,16505184628274901),(-2719696793371279,-904961956035112),(2152720621883097,3351037690157899)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (527,2938,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(7074237752028440,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LRL : Box := [(7074237752028440,9432317002704587),(314803579965265592,315687859684269147),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit

def boxR05LRR : Box := [(7074237752028440,9432317002704587),(315687859684269147,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8610882487532388,9149062643003162),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-10878787173485114,-8159090380113836),(11348218619636181,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (527,2996,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-13598483966856393,-11603976241034700),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(12093437536600491,12916323731298582),(-5439393586742557,-2719696793371279),(329589993977601,2152720621883097)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨49795772230063616,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12814510049879808,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨9447311757984512,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (527,3001,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LLLL : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LLLL : FullHigh.Rule := .corner [⟨⟨51727081360902912,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨20330512677025024,[2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07LLLL : EfficientHigh.check ruleR07LLLL boxR07LLLL = true := by decide +kernel

theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLL boxR07LLLL).symm.trans geometryR07LLLL) hit

def boxR07LLLR : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := by decide +kernel

theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 2 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(313919300246262037,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-8159090380113836,-7819128280942427),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨49823905550638080,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨3374017865313536,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨18859670621976320,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,9956332876209323),(-7819128280942427,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨49823905550638080,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨3374017865313536,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨18859670621976320,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9956332876209323,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨49823905550638080,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨3374017865313536,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨18859670621976320,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (527,3002,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR08LLLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LLLL : FullHigh.Rule := .corner [⟨⟨11531363064631808,[0, 9, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨37564487024618496,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨2389085832133120,[7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨20572658116544512,[0, 9, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08LLLL : EfficientHigh.check ruleR08LLLL boxR08LLLL = true := by decide +kernel

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLL boxR08LLLL).symm.trans geometryR08LLLL) hit

def boxR08LLLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := by decide +kernel

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 2 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,312150740808254927),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11032693187150872,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨32772049015634176,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15135928471902464,[5, 0, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3261007976004608,[0, 9, 7, 1, 4]⟩,.terminal⟩,⟨⟨1791642112452096,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨6864031607932672,[8, 5, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12232934854001920,[7, 1, 11, 8, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨32772049015634176,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15135928471902464,[5, 0, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3261007976004608,[0, 9, 7, 1, 4]⟩,.terminal⟩,⟨⟨1791642112452096,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨6864031607932672,[8, 5, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12232934854001920,[7, 1, 11, 8, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨32772049015634176,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15135928471902464,[5, 0, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3261007976004608,[0, 9, 7, 1, 4]⟩,.terminal⟩,⟨⟨1791642112452096,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨6864031607932672,[8, 5, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12232934854001920,[7, 1, 11, 8, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (527,3023,10,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(15069044353181679,16885778428464429),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 2, 7, 1, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (527,3023,11,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLLL : EfficientHigh.check ruleR10LLLL boxR10LLLL = true := by decide +kernel

theorem areaR10LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLL boxR10LLLL).symm.trans geometryR10LLLL) hit

def boxR10LLLR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLLRL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-9178976677628066),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLLRLL : Box := [(0,4716158501352293),(311266461089251372,311708600948753149),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-9178976677628066),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLLRLLL : Box := [(0,4716158501352293),(311266461089251372,311708600948753149),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-9178976677628066),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LLLRLLL : EfficientHigh.check ruleR10LLLRLLL boxR10LLLRLLL = true := by decide +kernel

theorem areaR10LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRLLL boxR10LLLRLLL).symm.trans geometryR10LLLRLLL) hit

def boxR10LLLRLLR : Box := [(0,4716158501352293),(311266461089251372,311708600948753149),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-9178976677628066),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLLRLLR : EfficientHigh.check ruleR10LLLRLLR boxR10LLLRLLR = true := by decide +kernel

theorem areaR10LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRLLR boxR10LLLRLLR).symm.trans geometryR10LLLRLLR) hit

theorem areaR10LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLRLL 6 hit with left | right
  · exact areaR10LLLRLLL p w left
  · exact areaR10LLLRLLR p w right

def boxR10LLLRLR : Box := [(0,4716158501352293),(311708600948753149,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-9178976677628066),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLLRLR : FullHigh.Rule := .corner [⟨⟨17282368216789760,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨52654662196290816,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨1978614867789824,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨141948757057536,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10LLLRLR : EfficientHigh.check ruleR10LLLRLR boxR10LLLRLR = true := by decide +kernel

theorem areaR10LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRLR boxR10LLLRLR).symm.trans geometryR10LLLRLR) hit

theorem areaR10LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLRL 1 hit with left | right
  · exact areaR10LLLRLL p w left
  · exact areaR10LLLRLR p w right

def boxR10LLLRR : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9178976677628066,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLLRR : FullHigh.Rule := .corner [⟨⟨15191028977116416,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨52138167821903616,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨4284344339070208,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨444052899837696,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10LLLRR : EfficientHigh.check ruleR10LLLRR boxR10LLLRR = true := by decide +kernel

theorem areaR10LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLLRR boxR10LLLRR).symm.trans geometryR10LLLRR) hit

theorem areaR10LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLLR 5 hit with left | right
  · exact areaR10LLLRL p w left
  · exact areaR10LLLRR p w right

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLL 2 hit with left | right
  · exact areaR10LLLL p w left
  · exact areaR10LLLR p w right

def boxR10LLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11032693187150872),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨15191028977116416,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨52138167821903616,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨4284344339070208,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨444052899837696,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11032693187150872,11301783264886259),(-9518938776799475,-8839014578456656),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨15191028977116416,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨52138167821903616,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨4284344339070208,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨444052899837696,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-8839014578456656,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨15191028977116416,[0, 7, 1, 4]⟩,.terminal⟩,⟨⟨52138167821903616,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨4284344339070208,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨444052899837696,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (527,3026,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨49619497447915264,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨13982124710002176,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨8455971880010496,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (527,3026,17,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,1919600614227534),(-21757574346970227,-10878787173485114),(1362181801724572,3814876025859743),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (527,3422,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(0,3537118876014220),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(297117985585194491,311266461089251372),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLL : EfficientHigh.check ruleR13RLRLL boxR13RLRLL = true := by decide +kernel

theorem areaR13RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLL boxR13RLRLL).symm.trans geometryR13RLRLL) hit

def boxR13RLRLR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13RLRLRL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13RLRLRLL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR13RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLRLL : EfficientHigh.check ruleR13RLRLRLL boxR13RLRLRLL = true := by decide +kernel

theorem areaR13RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLL boxR13RLRLRLL).symm.trans geometryR13RLRLRLL) hit

def boxR13RLRLRLR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRLRLRL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RLRLRLRL : EfficientHigh.check ruleR13RLRLRLRL boxR13RLRLRLRL = true := by decide +kernel

theorem areaR13RLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLRL boxR13RLRLRLRL).symm.trans geometryR13RLRLRLRL) hit

def boxR13RLRLRLRR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13RLRLRLRRL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR13RLRLRLRRLL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(0,7069435082784319),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR13RLRLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLRLRRLL : EfficientHigh.check ruleR13RLRLRLRRLL boxR13RLRLRLRRLL = true := by decide +kernel

theorem areaR13RLRLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLRRLL boxR13RLRLRLRRLL).symm.trans geometryR13RLRLRLRRLL) hit

def boxR13RLRLRLRRLR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(0,7069435082784319),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR13RLRLRLRRLR : FullHigh.Rule := .corner [⟨⟨67790157740811776,[10, 1, 11, 4, 12, 9, 2]⟩,.terminal⟩,⟨⟨4267436297116160,[2, 10, 1, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)

theorem geometryR13RLRLRLRRLR : EfficientHigh.check ruleR13RLRLRLRRLR boxR13RLRLRLRRLR = true := by decide +kernel

theorem areaR13RLRLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLRRLR boxR13RLRLRLRRLR).symm.trans geometryR13RLRLRLRRLR) hit

theorem areaR13RLRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLRLRRL 3 hit with left | right
  · exact areaR13RLRLRLRRLL p w left
  · exact areaR13RLRLRLRRLR p w right

def boxR13RLRLRLRRR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13RLRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLRLRRR : EfficientHigh.check ruleR13RLRLRLRRR boxR13RLRLRLRRR = true := by decide +kernel

theorem areaR13RLRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRLRRR boxR13RLRLRLRRR).symm.trans geometryR13RLRLRLRRR) hit

theorem areaR13RLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLRLRR 8 hit with left | right
  · exact areaR13RLRLRLRRL p w left
  · exact areaR13RLRLRLRRR p w right

theorem areaR13RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLRLR 5 hit with left | right
  · exact areaR13RLRLRLRL p w left
  · exact areaR13RLRLRLRR p w right

theorem areaR13RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLRL 7 hit with left | right
  · exact areaR13RLRLRLL p w left
  · exact areaR13RLRLRLR p w right

def boxR13RLRLRR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRLRR : EfficientHigh.check ruleR13RLRLRR boxR13RLRLRR = true := by decide +kernel

theorem areaR13RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRLRR boxR13RLRLRR).symm.trans geometryR13RLRLRR) hit

theorem areaR13RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRLR 8 hit with left | right
  · exact areaR13RLRLRL p w left
  · exact areaR13RLRLRR p w right

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRL 7 hit with left | right
  · exact areaR13RLRLL p w left
  · exact areaR13RLRLR p w right

def boxR13RLRR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRL : EfficientHigh.check ruleR13RLRRL boxR13RLRRL = true := by decide +kernel

theorem areaR13RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRL boxR13RLRRL).symm.trans geometryR13RLRRL) hit

def boxR13RLRRR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13RLRRRL : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RLRRRL : EfficientHigh.check ruleR13RLRRRL boxR13RLRRRL = true := by decide +kernel

theorem areaR13RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRL boxR13RLRRRL).symm.trans geometryR13RLRRRL) hit

def boxR13RLRRRR : Box := [(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLRRRR : EfficientHigh.check ruleR13RLRRRR boxR13RLRRRR = true := by decide +kernel

theorem areaR13RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRRRR boxR13RLRRRR).symm.trans geometryR13RLRRRR) hit

theorem areaR13RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRRR 8 hit with left | right
  · exact areaR13RLRRRL p w left
  · exact areaR13RLRRRR p w right

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLRR 7 hit with left | right
  · exact areaR13RLRRL p w left
  · exact areaR13RLRRR p w right

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 3 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(11790396253380733,14148475504056880),(297117985585194491,311266461089251372),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(0,7069435082784319),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (527,3422,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-21757574346970227,-10878787173485114),(240118961764468,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,10363527818101864),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (527,3422,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(0,3537118876014220),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(9432317002704587,14148475504056880),(282969510081137611,297117985585194491),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRL : Box := [(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15RLRL : EfficientHigh.check ruleR15RLRL boxR15RLRL = true := by decide +kernel

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRL boxR15RLRL).symm.trans geometryR15RLRL) hit

def boxR15RLRR : Box := [(9432317002704587,11790396253380733),(282969510081137611,297117985585194491),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15RLRR : EfficientHigh.check ruleR15RLRR boxR15RLRR = true := by decide +kernel

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRR boxR15RLRR).symm.trans geometryR15RLRR) hit

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 3 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(11790396253380733,14148475504056880),(282969510081137611,297117985585194491),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (527,3422,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B009
