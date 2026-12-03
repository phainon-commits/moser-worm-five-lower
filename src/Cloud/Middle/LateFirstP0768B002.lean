import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(367860363105478894,374934600857507334),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11379938372531678,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,6941,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(-7018302293479065,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6552163158799589),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (768,8174,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-6119317785085377,-5779355685913967),(-3229080932824647,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit

def boxR02LRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR02LRRL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR02LRRL : FullHigh.Rule := .corner [⟨⟨25635818980375296,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨15079486156684800,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨31342288900867840,[12, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LRRL : EfficientHigh.check ruleR02LRRL boxR02LRRL = true := by decide +kernel

theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRL boxR02LRRL).symm.trans geometryR02LRRL) hit

def boxR02LRRR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR02LRRRL : Box := [(67205258644270184,67794778456939221),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR02LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LRRRL : EfficientHigh.check ruleR02LRRRL boxR02LRRRL = true := by decide +kernel

theorem areaR02LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRRL boxR02LRRRL).symm.trans geometryR02LRRRL) hit

def boxR02LRRRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR02LRRRRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR02LRRRRLL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5609374636328262),(-2690900777353873,-2152720621883098)]

def ruleR02LRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LRRRRLL : EfficientHigh.check ruleR02LRRRRLL boxR02LRRRRLL = true := by decide +kernel

theorem areaR02LRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRRRLL boxR02LRRRRLL).symm.trans geometryR02LRRRRLL) hit

def boxR02LRRRRLR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5609374636328262,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR02LRRRRLRL : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5609374636328262,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR02LRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LRRRRLRL : EfficientHigh.check ruleR02LRRRRLRL boxR02LRRRRLRL = true := by decide +kernel

theorem areaR02LRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRRRLRL boxR02LRRRRLRL).symm.trans geometryR02LRRRRLRL) hit

def boxR02LRRRRLRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,4421398595017775),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5609374636328262,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR02LRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 12, 0]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LRRRRLRR : EfficientHigh.check ruleR02LRRRRLRR boxR02LRRRRLRR = true := by decide +kernel

theorem areaR02LRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRRRLRR boxR02LRRRRLRR).symm.trans geometryR02LRRRRLRR) hit

theorem areaR02LRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRRRLR 4 hit with left | right
  · exact areaR02LRRRRLRL p w left
  · exact areaR02LRRRRLRR p w right

theorem areaR02LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRRRL 7 hit with left | right
  · exact areaR02LRRRRLL p w left
  · exact areaR02LRRRRLR p w right

def boxR02LRRRRR : Box := [(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(4421398595017775,5305678314021330),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR02LRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02LRRRRR : EfficientHigh.check ruleR02LRRRRR boxR02LRRRRR = true := by decide +kernel

theorem areaR02LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRRRR boxR02LRRRRR).symm.trans geometryR02LRRRRR) hit

theorem areaR02LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRRR 2 hit with left | right
  · exact areaR02LRRRRL p w left
  · exact areaR02LRRRRR p w right

theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRRR 0 hit with left | right
  · exact areaR02LRRRL p w left
  · exact areaR02LRRRR p w right

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 5 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,8672,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨53174576299614720,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨18883017738313216,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR03RL : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-6119317785085377,-5779355685913967),(-2690900777353873,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨53174576299614720,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨18883017738313216,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨1872039997605120,[0, 9, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨39654245891086336,[2, 1, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨29793543350293760,[9, 2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨737764798942720,[0, 9, 6, 2, 1, 5, 12]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) .done .done))))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (768,8837,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7724856546634504,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-5595871696227499),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,8967,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-11249819651521749,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8984802313362123),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,9879,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RL : Box := [(57772941641565597,58362461454234633),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-9926333858659455),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9926333858659455,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9926333858659455,-9707091963471611),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLLRL : EfficientHigh.check ruleR06RRLLRL boxR06RRLLRL = true := by decide +kernel

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRL boxR06RRLLRL).symm.trans geometryR06RRLLRL) hit

def boxR06RRLLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9707091963471611,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-9707091963471611,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLLRRLL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-9707091963471611,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRLL : EfficientHigh.check ruleR06RRLLRRLL boxR06RRLLRRLL = true := by decide +kernel

theorem areaR06RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLL boxR06RRLLRRLL).symm.trans geometryR06RRLLRRLL) hit

def boxR06RRLLRRLR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9707091963471611,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLLRRLRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9707091963471611,-9487850068283766),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRLRL : EfficientHigh.check ruleR06RRLLRRLRL boxR06RRLLRRLRL = true := by decide +kernel

theorem areaR06RRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLRL boxR06RRLLRRLRL).symm.trans geometryR06RRLLRRLRL) hit

def boxR06RRLLRRLRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9707091963471611,-9487850068283766),(-17678029156913310,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRLLRRLRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9707091963471611,-9487850068283766),(-17678029156913310,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR06RRLLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRLRRL : EfficientHigh.check ruleR06RRLLRRLRRL boxR06RRLLRRLRRL = true := by decide +kernel

theorem areaR06RRLLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLRRL boxR06RRLLRRLRRL).symm.trans geometryR06RRLLRRLRRL) hit

def boxR06RRLLRRLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9707091963471611,-9487850068283766),(-17678029156913310,-16318180760227671),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLLRRLRRR : FullHigh.Rule := .corner [⟨⟨31513508025024768,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨25892787139540992,[4, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨14651298873362176,[4, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRLRRR : EfficientHigh.check ruleR06RRLLRRLRRR boxR06RRLLRRLRRR = true := by decide +kernel

theorem areaR06RRLLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRLRRR boxR06RRLLRRLRRR).symm.trans geometryR06RRLLRRLRRR) hit

theorem areaR06RRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRLRR 7 hit with left | right
  · exact areaR06RRLLRRLRRL p w left
  · exact areaR06RRLLRRLRRR p w right

theorem areaR06RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRLR 5 hit with left | right
  · exact areaR06RRLLRRLRL p w left
  · exact areaR06RRLLRRLRR p w right

theorem areaR06RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRL 3 hit with left | right
  · exact areaR06RRLLRRLL p w left
  · exact areaR06RRLLRRLR p w right

def boxR06RRLLRRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-9707091963471611,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRR : EfficientHigh.check ruleR06RRLLRRR boxR06RRLLRRR = true := by decide +kernel

theorem areaR06RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRR boxR06RRLLRRR).symm.trans geometryR06RRLLRRR) hit

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRR 2 hit with left | right
  · exact areaR06RRLLRRL p w left
  · exact areaR06RRLLRRR p w right

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 4 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 4 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(58362461454234633,58951981266903670),(350174768725407793,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10364817649035143,-9487850068283766),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 1 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9487850068283766,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR06RRRL : Box := [(58362461454234633,58951981266903670),(346637649849393573,350174768725407793),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9487850068283766,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(58362461454234633,58951981266903670),(350174768725407793,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9487850068283766,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (0,0) .done .done) .done)

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 1 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (768,10243,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10325139855454098,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-6014555140625476),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,10518,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨64909700487030784,[4, 0, 2, 10, 11]⟩,.terminal⟩,⟨⟨5288827885430016,[4, 2, 10, 1, 8]⟩,.terminal⟩,⟨⟨23151775808768,[4, 5, 2, 1, 8]⟩,.terminal⟩,⟨⟨1835913889658368,[4, 5, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,10539,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-110179664163693),(-21757574346970227,-16318180760227671),(-11448974591651595,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,10541,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-1597624225635978),(-16318180760227671,-10878787173485114),(-11994455622550292,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,10541,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨67220622194839040,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2418485921544448,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨2418485921544448,[4, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨67220622194839040,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2418485921544448,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨2418485921544448,[4, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,340447691816368688),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨25169527402927104,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨35260719833577984,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨11627346801422848,[4, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done))

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(68384298269608258,70742377520284405),(340447691816368688,341331971535372243),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-5714256558624292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨67220622194839040,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2418485921544448,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨2418485921544448,[4, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (768,11065,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(364323244229464673,367860363105478894),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(364323244229464673,366091803667471783),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨10506535984214784,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨5035740899297280,[10, 1, 11, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5470795084917504,[10, 1, 3, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨51044522069498368,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(70742377520284405,75458536021636699),(366091803667471783,367860363105478894),(0,7074237752028440),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(366091803667471783,367860363105478894),(0,7074237752028440),(-22437498545313047,-22097536446141637),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨10506535984214784,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨5035740899297280,[10, 1, 11, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5470795084917504,[10, 1, 3, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨51044522069498368,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(70742377520284405,75458536021636699),(366091803667471783,367860363105478894),(0,7074237752028440),(-22097536446141637,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,73100456770960552),(366091803667471783,367860363105478894),(0,7074237752028440),(-22097536446141637,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RRLL : Box := [(70742377520284405,73100456770960552),(366091803667471783,367860363105478894),(0,7074237752028440),(-22097536446141637,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-10892375434280816),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLL : EfficientHigh.check ruleR12RRLL boxR12RRLL = true := by decide +kernel

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLL boxR12RRLL).symm.trans geometryR12RRLL) hit

def boxR12RRLR : Box := [(70742377520284405,73100456770960552),(366091803667471783,367860363105478894),(0,7074237752028440),(-22097536446141637,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-10892375434280816,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 6 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(73100456770960552,75458536021636699),(366091803667471783,367860363105478894),(0,7074237752028440),(-22097536446141637,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8868427137263048),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨10506535984214784,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨5035740899297280,[10, 1, 11, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5470795084917504,[10, 1, 3, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨51044522069498368,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,11264,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨25727179024709632,[10, 1, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨23165207506609152,[4, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨23165207506609152,[4, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,11327,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4870936271408925),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨23730545097500160,[10, 1, 3, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨24163524470214144,[4, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨24163524470213632,[4, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,11327,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LLLL : FullHigh.Rule := .corner [⟨⟨69395849554544384,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨2150418672028160,[2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨511325811355392,[7, 1, 3, 4, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15LLLL : EfficientHigh.check ruleR15LLLL boxR15LLLL = true := by decide +kernel

theorem areaR15LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLL boxR15LLLL).symm.trans geometryR15LLLL) hit

def boxR15LLLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLLRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLLRLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-23117422743655867),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15LLLRLL : EfficientHigh.check ruleR15LLLRLL boxR15LLLRLL = true := by decide +kernel

theorem areaR15LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLL boxR15LLLRLL).symm.trans geometryR15LLLRLL) hit

def boxR15LLLRLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def boxR15LLLRLRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-23117422743655867,-22437498545313047),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LLLRLRL : FullHigh.Rule := .corner [⟨⟨68893254102914816,[4, 0, 2, 1, 3]⟩,.terminal⟩,⟨⟨2568287229796864,[2, 7, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨596052705216256,[7, 1, 3, 4, 9, 2]⟩,.terminal⟩] .done

theorem geometryR15LLLRLRL : EfficientHigh.check ruleR15LLLRLRL boxR15LLLRLRL = true := by decide +kernel

theorem areaR15LLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLRL boxR15LLLRLRL).symm.trans geometryR15LLLRLRL) hit

def boxR15LLLRLRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15LLLRLRR : EfficientHigh.check ruleR15LLLRLRR boxR15LLLRLRR = true := by decide +kernel

theorem areaR15LLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLRR boxR15LLLRLRR).symm.trans geometryR15LLLRLRR) hit

theorem areaR15LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLRLR 3 hit with left | right
  · exact areaR15LLLRLRL p w left
  · exact areaR15LLLRLRR p w right

theorem areaR15LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLRL 3 hit with left | right
  · exact areaR15LLLRLL p w left
  · exact areaR15LLLRLR p w right

def boxR15LLLRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15LLLRR : EfficientHigh.check ruleR15LLLRR boxR15LLLRR = true := by decide +kernel

theorem areaR15LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRR boxR15LLLRR).symm.trans geometryR15LLLRR) hit

theorem areaR15LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLR 0 hit with left | right
  · exact areaR15LLLRL p w left
  · exact areaR15LLLRR p w right

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLL 1 hit with left | right
  · exact areaR15LLLL p w left
  · exact areaR15LLLR p w right

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 0 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8213181493942317,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,11962,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B002
