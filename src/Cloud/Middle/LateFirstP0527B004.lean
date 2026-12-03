import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19717801751941769,-19377839652770359),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨23729317805384448,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨32802099739250688,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15526176493292800,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RL : Box := [(0,1179039625338073),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨23729317805384448,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨32802099739250688,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15526176493292800,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(1179039625338073,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19377839652770359,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RRL : Box := [(1179039625338073,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19377839652770359,-19207858603184654),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨23729317805384448,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨32802099739250688,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15526176493292800,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(1179039625338073,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 1, 11, 5, 0]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (527,2303,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2693227517065356,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 8, 5, 4, 9, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (527,2318,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(0,3537118876014220),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2870251408338333,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 4, 9, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (527,2318,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12647233653563194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(4716158501352293,9432317002704587),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRLL : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR03LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRLL : EfficientHigh.check ruleR03LRLL boxR03LRLL = true := by decide +kernel

theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLL boxR03LRLL).symm.trans geometryR03LRLL) hit

def boxR03LRLR : Box := [(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRLR : EfficientHigh.check ruleR03LRLR boxR03LRLR = true := by decide +kernel

theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLR boxR03LRLR).symm.trans geometryR03LRLR) hit

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 7 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRRL : Box := [(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR03LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRL : EfficientHigh.check ruleR03LRRL boxR03LRRL = true := by decide +kernel

theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRL boxR03LRRL).symm.trans geometryR03LRRL) hit

def boxR03LRRR : Box := [(4716158501352293,9432317002704587),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12647233653563194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRR : EfficientHigh.check ruleR03LRRR boxR03LRRR = true := by decide +kernel

theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRR boxR03LRRR).symm.trans geometryR03LRRR) hit

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 7 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨8971952462946048,[2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨22334978332528384,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨40750663242453504,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (527,2318,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨29514635243779584,[2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨42542958794148352,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (527,2318,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2983298244168796),(2152720621883097,3456604947727225)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨29514635243779584,[2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨42542958794148352,[7, 1, 8, 5, 0, 2]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (527,2318,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨39029742087154688,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨20344709332723200,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨12683142618050048,[2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (527,2320,13,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(10763603109415485,11518229145281448),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,7958517471031995),(-20397725950284588,-19717801751941769),(10763603109415485,11518229145281448),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨55931541119279360,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7334097943318016,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨8791954975330560,[2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,7958517471031995),(-19717801751941769,-19037877553598949),(10763603109415485,11518229145281448),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 10, 1, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (527,2326,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11839963420357033,12916323731298582),(-13598483966856393,-12238635570170754),(13173031792362462,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨55931541119279360,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7334097943318016,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨8791954975330560,[2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (527,2326,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,3537118876014219),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(8814791067140916,9687242798473936),(-13003550293306427,-12918559768513574),(12781778692430888,12916323731298582),(-5439393586742557,-4196996726466933),(2152720621883097,2821487152149107)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 11, 4, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (527,2362,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(312813950597507593,313035020527258482),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(9072684475626720,9687242798473936),(-13088540818099279,-13003550293306427),(12781778692430888,12916323731298582),(-5439393586742557,-4451708071600022),(2152720621883097,2683602063653770)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (527,2362,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(311708600948753149,312150740808254927),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-11898673470999344,-11558711371827934),(12109053498092420,12378143575827807),(-4079545190056918,-2719696793371279),(2930245840558372,4305441243766194)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (527,2375,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨49172259770038784,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨2558551239274752,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨20326783028614400,[0, 9, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (527,2375,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10024303723801391),(-12238635570170754,-11558711371827934),(12378143575827807,12840027709579344),(-4079545190056918,-2719696793371279),(2152720621883097,3076951499139892)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (527,2423,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10051466554449929),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3186107945468247)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (527,2428,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit

def boxR15LLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRLL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRLL : EfficientHigh.check ruleR15LLRLL boxR15LLRLL = true := by decide +kernel

theorem areaR15LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLL boxR15LLRLL).symm.trans geometryR15LLRLL) hit

def boxR15LLRLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRLRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRLRLL : Box := [(0,4716158501352293),(312150740808254927,312592880667756704),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRLRLL : EfficientHigh.check ruleR15LLRLRLL boxR15LLRLRLL = true := by decide +kernel

theorem areaR15LLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLRLL boxR15LLRLRLL).symm.trans geometryR15LLRLRLL) hit

def boxR15LLRLRLR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRLRLRL : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15LLRLRLRL : EfficientHigh.check ruleR15LLRLRLRL boxR15LLRLRLRL = true := by decide +kernel

theorem areaR15LLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLRLRL boxR15LLRLRLRL).symm.trans geometryR15LLRLRLRL) hit

def boxR15LLRLRLRR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRLRLRR : EfficientHigh.check ruleR15LLRLRLRR boxR15LLRLRLRR = true := by decide +kernel

theorem areaR15LLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLRLRR boxR15LLRLRLRR).symm.trans geometryR15LLRLRLRR) hit

theorem areaR15LLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRLRLR 6 hit with left | right
  · exact areaR15LLRLRLRL p w left
  · exact areaR15LLRLRLRR p w right

theorem areaR15LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRLRL 1 hit with left | right
  · exact areaR15LLRLRLL p w left
  · exact areaR15LLRLRLR p w right

def boxR15LLRLRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7516377611530217,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRLRR : EfficientHigh.check ruleR15LLRLRR boxR15LLRLRR = true := by decide +kernel

theorem areaR15LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRLRR boxR15LLRLRR).symm.trans geometryR15LLRLRR) hit

theorem areaR15LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRLR 2 hit with left | right
  · exact areaR15LLRLRL p w left
  · exact areaR15LLRLRR p w right

theorem areaR15LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRL 5 hit with left | right
  · exact areaR15LLRLL p w left
  · exact areaR15LLRLR p w right

def boxR15LLRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRRL : EfficientHigh.check ruleR15LLRRL boxR15LLRRL = true := by decide +kernel

theorem areaR15LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRL boxR15LLRRL).symm.trans geometryR15LLRRL) hit

def boxR15LLRRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRRRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRRRLL : Box := [(0,4716158501352293),(312150740808254927,312592880667756704),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRRRLL : EfficientHigh.check ruleR15LLRRRLL boxR15LLRRRLL = true := by decide +kernel

theorem areaR15LLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRRLL boxR15LLRRRLL).symm.trans geometryR15LLRRRLL) hit

def boxR15LLRRRLR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLRRRLRL : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLRRRLRL : EfficientHigh.check ruleR15LLRRRLRL boxR15LLRRRLRL = true := by decide +kernel

theorem areaR15LLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRRLRL boxR15LLRRRLRL).symm.trans geometryR15LLRRRLRL) hit

def boxR15LLRRRLRR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRRRLRR : EfficientHigh.check ruleR15LLRRRLRR boxR15LLRRRLRR = true := by decide +kernel

theorem areaR15LLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRRLRR boxR15LLRRRLRR).symm.trans geometryR15LLRRRLRR) hit

theorem areaR15LLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRRRLR 6 hit with left | right
  · exact areaR15LLRRRLRL p w left
  · exact areaR15LLRRRLRR p w right

theorem areaR15LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRRRL 1 hit with left | right
  · exact areaR15LLRRRLL p w left
  · exact areaR15LLRRRLR p w right

def boxR15LLRRRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7516377611530217,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LLRRRR : EfficientHigh.check ruleR15LLRRRR boxR15LLRRRR = true := by decide +kernel

theorem areaR15LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLRRRR boxR15LLRRRR).symm.trans geometryR15LLRRRR) hit

theorem areaR15LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRRR 2 hit with left | right
  · exact areaR15LLRRRL p w left
  · exact areaR15LLRRRR p w right

theorem areaR15LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLRR 5 hit with left | right
  · exact areaR15LLRRL p w left
  · exact areaR15LLRRR p w right

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLR 4 hit with left | right
  · exact areaR15LLRL p w left
  · exact areaR15LLRR p w right

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7958517471031995,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (527,2439,9,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B004
