import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B051
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,31055,19,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6482748637310972),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,-185028048818710)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨25283046461642240,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨35396210268799232,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨11378337307486464,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,31055,20,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6482603801546956),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,-207999289222061)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,31055,21,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨24995575015223808,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨35587809446788352,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨11474209575915776,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,31055,32,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,341331971535372243),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨47740622360948480,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23163950586164992,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨1153021090814464,[6, 2, 10, 1, 3, 5, 4, 9]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,31074,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit

def boxR05LLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRRLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRRLLL : Box := [(74279496396298625,74869016208967662),(346637649849393573,347079789708895350),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRLLL : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRLLL : EfficientHigh.check ruleR05LLRRLLL boxR05LLRRLLL = true := by decide +kernel

theorem areaR05LLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLLL boxR05LLRRLLL).symm.trans geometryR05LLRRLLL) hit

def boxR05LLRRLLR : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRRLLRL : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRLLRL : FullHigh.Rule := .corner [⟨⟨63579887102866944,[8, 4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8477706935060992,[1, 3, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR05LLRRLLRL : EfficientHigh.check ruleR05LLRRLLRL boxR05LLRRLLRL = true := by decide +kernel

theorem areaR05LLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLLRL boxR05LLRRLLRL).symm.trans geometryR05LLRRLLRL) hit

def boxR05LLRRLLRR : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRRLLRRL : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRLLRRL : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRLLRRL : EfficientHigh.check ruleR05LLRRLLRRL boxR05LLRRLLRRL = true := by decide +kernel

theorem areaR05LLRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLLRRL boxR05LLRRLLRRL).symm.trans geometryR05LLRRLLRRL) hit

def boxR05LLRRLLRRR : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-6189071787913905),(-11558711371827934,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LLRRLLRRRL : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-6189071787913905),(-11558711371827934,-11218749272656524),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRLLRRRL : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRLLRRRL : EfficientHigh.check ruleR05LLRRLLRRRL boxR05LLRRLLRRRL = true := by decide +kernel

theorem areaR05LLRRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLLRRRL boxR05LLRRLLRRRL).symm.trans geometryR05LLRRLLRRRL) hit

def boxR05LLRRLLRRRR : Box := [(74869016208967662,75458536021636699),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-6189071787913905),(-11218749272656524,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LLRRLLRRRR : EfficientHigh.check ruleR05LLRRLLRRRR boxR05LLRRLLRRRR = true := by decide +kernel

theorem areaR05LLRRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLLRRRR boxR05LLRRLLRRRR).symm.trans geometryR05LLRRLLRRRR) hit

theorem areaR05LLRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRLLRRR 5 hit with left | right
  · exact areaR05LLRRLLRRRL p w left
  · exact areaR05LLRRLLRRRR p w right

theorem areaR05LLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRLLRR 5 hit with left | right
  · exact areaR05LLRRLLRRL p w left
  · exact areaR05LLRRLLRRR p w right

theorem areaR05LLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRLLR 3 hit with left | right
  · exact areaR05LLRRLLRL p w left
  · exact areaR05LLRRLLRR p w right

theorem areaR05LLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRLL 0 hit with left | right
  · exact areaR05LLRRLLL p w left
  · exact areaR05LLRRLLR p w right

def boxR05LLRRLR : Box := [(74279496396298625,75458536021636699),(347079789708895350,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-6189071787913905),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRLR : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRLR : EfficientHigh.check ruleR05LLRRLR boxR05LLRRLR = true := by decide +kernel

theorem areaR05LLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRLR boxR05LLRRLR).symm.trans geometryR05LLRRLR) hit

theorem areaR05LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRL 1 hit with left | right
  · exact areaR05LLRRLL p w left
  · exact areaR05LLRRLR p w right

def boxR05LLRRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6189071787913905,-5919981710178518),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LLRRR : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRRR : EfficientHigh.check ruleR05LLRRR boxR05LLRRR = true := by decide +kernel

theorem areaR05LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRR boxR05LLRRR).symm.trans geometryR05LLRRR) hit

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRR 4 hit with left | right
  · exact areaR05LLRRL p w left
  · exact areaR05LLRRR p w right

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 5 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨59023408726436352,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11936144269790976,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1098041041700608,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (768,31112,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5455214552089524),(-4079545190056918,-2719696793371279),(-4305441243766195,-1356955464429001)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨35821030632130560,[9, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22733382595443200,[2, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6402812867987968,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7100367942366208,[2, 1, 11, 3, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,31177,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-11346156331294816,-10878787173485114),(-8853720182319908,-8610882487532389),(-5439393586742557,-5007989094693124),(-9842953494582377,-9558933443650300),(-2719696793371279,-1359848396685640),(-2152720621883098,-1885828661053836)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,32001,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(-11773271955347111,-10878787173485114),(-9071519304331128,-8610882487532389),(-5439393586742557,-4759469388399738),(-9899965462985185,-9340034722754061),(-1359848396685640,-26223920198223),(-2152720621883098,-1692042011679816)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,32001,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9530560045421927,-8610882487532389),(-5439393586742557,-4759469388399738),(-10107058988250190,-9037591706754309),(-2719696793371279,-1359848396685640),(-2152720621883098,-1364486924157845)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,32002,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-9703830456621468,-8610882487532389),(-5439393586742557,-4759469388399738),(-10109434006549680,-8877517202750933),(-1359848396685640,0),(-2152720621883098,-1229525212252627)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,32002,7,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-10002077558920393,-8610882487532389),(-13598483966856393,-12918559768513574),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨43481633654573056,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨28575960383354880,[8, 4, 0, 5, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,32274,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10111600778402401,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,32345,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10536776612023194,-8610882487532389),(-13598483966856393,-10878787173485114),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,32345,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-12003322309496658),(-9149062643003164,-8610882487532389),(-12494993611471593,-10878787173485114),(-12916323731298583,-12287045483141298),(-2719696793371279,0),(-2152720621883098,-708504852226045)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨40829300071710208,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨5233906644486656,[8, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨25994387321731072,[1, 8, 12, 0, 5, 6, 2]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,32354,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-13598483966856393,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-13598483966856393,-12238635570170754),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 6, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(66026219018932111,75458536021636699),(385545957485549994,389083076361564214),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-12238635570170754,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RL : Box := [(66026219018932111,75458536021636699),(385545957485549994,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-12238635570170754,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-12238635570170754,-11558711371827934),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 6, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(66026219018932111,75458536021636699),(385545957485549994,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RLRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RLRLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RLRLLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RLRLLLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-18868692447693388),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLLL : EfficientHigh.check ruleR15RLRLLLL boxR15RLRLLLL = true := by decide +kernel

theorem areaR15RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLLL boxR15RLRLLLL).symm.trans geometryR15RLRLLLL) hit

def boxR15RLRLLLR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RLRLLLRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLLRL : EfficientHigh.check ruleR15RLRLLLRL boxR15RLRLLLRL = true := by decide +kernel

theorem areaR15RLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLLRL boxR15RLRLLLRL).symm.trans geometryR15RLRLLLRL) hit

def boxR15RLRLLLRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR15RLRLLLRR : EfficientHigh.check ruleR15RLRLLLRR boxR15RLRLLLRR = true := by decide +kernel

theorem areaR15RLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLLRR boxR15RLRLLLRR).symm.trans geometryR15RLRLLLRR) hit

theorem areaR15RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLLR 8 hit with left | right
  · exact areaR15RLRLLLRL p w left
  · exact areaR15RLRLLLRR p w right

theorem areaR15RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLL 3 hit with left | right
  · exact areaR15RLRLLLL p w left
  · exact areaR15RLRLLLR p w right

def boxR15RLRLLR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RLRLLRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-18868692447693388),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLRL : EfficientHigh.check ruleR15RLRLLRL boxR15RLRLLRL = true := by decide +kernel

theorem areaR15RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRL boxR15RLRLLRL).symm.trans geometryR15RLRLLRL) hit

def boxR15RLRLLRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15RLRLLRRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15RLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRLLRRL : EfficientHigh.check ruleR15RLRLLRRL boxR15RLRLLRRL = true := by decide +kernel

theorem areaR15RLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRRL boxR15RLRLLRRL).symm.trans geometryR15RLRLLRRL) hit

def boxR15RLRLLRRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR15RLRLLRRR : EfficientHigh.check ruleR15RLRLLRRR boxR15RLRLLRRR = true := by decide +kernel

theorem areaR15RLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLLRRR boxR15RLRLLRRR).symm.trans geometryR15RLRLLRRR) hit

theorem areaR15RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLRR 8 hit with left | right
  · exact areaR15RLRLLRRL p w left
  · exact areaR15RLRLLRRR p w right

theorem areaR15RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLLR 3 hit with left | right
  · exact areaR15RLRLLRL p w left
  · exact areaR15RLRLLRR p w right

theorem areaR15RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRLL 5 hit with left | right
  · exact areaR15RLRLLL p w left
  · exact areaR15RLRLLR p w right

def boxR15RLRLR : Box := [(66026219018932111,75458536021636699),(386430237204553549,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 6, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RLRLR : EfficientHigh.check ruleR15RLRLR boxR15RLRLR = true := by decide +kernel

theorem areaR15RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRLR boxR15RLRLR).symm.trans geometryR15RLRLR) hit

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRL 1 hit with left | right
  · exact areaR15RLRLL p w left
  · exact areaR15RLRLR p w right

def boxR15RLRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RLRRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RLRRLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RLRRLLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-18868692447693388),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15RLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLLL : EfficientHigh.check ruleR15RLRRLLL boxR15RLRRLLL = true := by decide +kernel

theorem areaR15RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLLL boxR15RLRRLLL).symm.trans geometryR15RLRRLLL) hit

def boxR15RLRRLLR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RLRRLLRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLLRL : EfficientHigh.check ruleR15RLRRLLRL boxR15RLRRLLRL = true := by decide +kernel

theorem areaR15RLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLLRL boxR15RLRRLLRL).symm.trans geometryR15RLRRLLRL) hit

def boxR15RLRRLLRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-11218749272656524),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLLRR : EfficientHigh.check ruleR15RLRRLLRR boxR15RLRRLLRR = true := by decide +kernel

theorem areaR15RLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLLRR boxR15RLRRLLRR).symm.trans geometryR15RLRRLLRR) hit

theorem areaR15RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLLR 8 hit with left | right
  · exact areaR15RLRRLLRL p w left
  · exact areaR15RLRRLLRR p w right

theorem areaR15RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLL 3 hit with left | right
  · exact areaR15RLRRLLL p w left
  · exact areaR15RLRRLLR p w right

def boxR15RLRRLR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RLRRLRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-21419204135159104,-18868692447693388),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLRL : EfficientHigh.check ruleR15RLRRLRL boxR15RLRRLRL = true := by decide +kernel

theorem areaR15RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRL boxR15RLRRLRL).symm.trans geometryR15RLRRLRL) hit

def boxR15RLRRLRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RLRRLRRL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLRRLRRLL : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-13185413809033971),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 6, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RLRRLRRLL : EfficientHigh.check ruleR15RLRRLRRLL boxR15RLRRLRRLL = true := by decide +kernel

theorem areaR15RLRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRRLL boxR15RLRRLRRLL).symm.trans geometryR15RLRRLRRLL) hit

def boxR15RLRRLRRLR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13185413809033971,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15RLRRLRRLR : EfficientHigh.check ruleR15RLRRLRRLR boxR15RLRRLRRLR = true := by decide +kernel

theorem areaR15RLRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRRLR boxR15RLRRLRRLR).symm.trans geometryR15RLRRLRRLR) hit

theorem areaR15RLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLRRL 6 hit with left | right
  · exact areaR15RLRRLRRLL p w left
  · exact areaR15RLRRLRRLR p w right

def boxR15RLRRLRRR : Box := [(66026219018932111,75458536021636699),(385545957485549994,386430237204553549),(0,7074237752028440),(-18868692447693388,-16318180760227671),(-10624581672662171,-8610882487532389),(-11218749272656524,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))))

theorem geometryR15RLRRLRRR : EfficientHigh.check ruleR15RLRRLRRR boxR15RLRRLRRR = true := by decide +kernel

theorem areaR15RLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRRR boxR15RLRRLRRR).symm.trans geometryR15RLRRLRRR) hit

theorem areaR15RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLRR 8 hit with left | right
  · exact areaR15RLRRLRRL p w left
  · exact areaR15RLRRLRRR p w right

theorem areaR15RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLR 3 hit with left | right
  · exact areaR15RLRRLRL p w left
  · exact areaR15RLRRLRR p w right

theorem areaR15RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRL 5 hit with left | right
  · exact areaR15RLRRLL p w left
  · exact areaR15RLRRLR p w right

def boxR15RLRRR : Box := [(66026219018932111,75458536021636699),(386430237204553549,387314516923557104),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-11558711371827934,-10878787173485114),(-13454503886769358,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 6, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RLRRR : EfficientHigh.check ruleR15RLRRR boxR15RLRRR = true := by decide +kernel

theorem areaR15RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRR boxR15RLRRR).symm.trans geometryR15RLRRR) hit

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRR 1 hit with left | right
  · exact areaR15RLRRL p w left
  · exact areaR15RLRRR p w right

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 7 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,75458536021636699),(387314516923557104,389083076361564214),(0,7074237752028440),(-21419204135159104,-16318180760227671),(-10624581672662171,-8610882487532389),(-12238635570170754,-10878787173485114),(-13454503886769358,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 6, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,32361,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B051
