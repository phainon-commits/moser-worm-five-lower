import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0000B059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,0) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨19393694913956864,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨23620221653845248,[7, 4, 0, 5, 6, 1]⟩,.terminal⟩,⟨⟨29043677470125824,[7, 4, 0, 2, 6, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (0,11923,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) .done (.branch (2,1) .done .done)) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(73100456770960552,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨19393694913956864,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨23620221653845248,[7, 4, 0, 5, 6, 1]⟩,.terminal⟩,⟨⟨29043677470125824,[7, 4, 0, 2, 6, 1]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (0,11923,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (0,11940,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (0,11940,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (0,11941,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (0,11941,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (0,11948,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (0,11948,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,11948,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨40083688113947392,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨31973905923980544,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (0,11948,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨40083688113947392,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨31973905923980544,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (0,11948,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RLL : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done) .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(68384298269608258,70742377520284405),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(68384298269608258,70742377520284405),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨40083688113947392,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨31973905923980544,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (0,11948,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(28296951008113761,35371188760142201),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(35371188760142201,42445426512170641),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨37940620256985344,[5, 6, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16025895651121920,[0, 5, 2, 1, 7]⟩,.terminal⟩,⟨⟨4213042783170816,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨13878035346649856,[0, 2, 1, 7, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (0,11953,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (0,11958,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (0,11958,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done))

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (0,11958,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (1,1) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(35371188760142201,38908307636156421),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (0,11958,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(38908307636156421,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (0,11959,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0000B059
