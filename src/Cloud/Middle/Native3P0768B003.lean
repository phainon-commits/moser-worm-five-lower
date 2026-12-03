import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,1046,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,1047,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨48315069880268800,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522383997282304,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6381761593200896,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3334903380230144,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨2503475186945792,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,2) (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done))) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨48315069880268800,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522383997282304,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6381761593200896,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3334903380230144,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨2503475186945792,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨48315069880268800,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522383997282304,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6381761593200896,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3334903380230144,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨2503475186945792,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨48315069880268800,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522383997282304,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6381761593200896,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3334903380230144,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨2503475186945792,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,1074,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨48315069880268800,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522383997282304,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6381761593200896,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3334903380230144,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨2503475186945792,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,0) .done .done) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨48315069880268800,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11522383997282304,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6381761593200896,[9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3334903380230144,[4, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨2503475186945792,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,2) (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done))) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,1074,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨10466091124736000,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨43513291284951552,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7612120503504640,[4, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨4032202995571968,[9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6433888129163776,[4, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨10466091124736000,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨43513291284951552,[6, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7612120503504640,[4, 9, 2, 1, 3]⟩,.terminal⟩,⟨⟨4032202995571968,[9, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6433888129163776,[4, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,1080,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,1082,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06LRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR06LRL : native3View.lookup (768,1092,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1092,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR06LRR : native3View.lookup (768,1092,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1092,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR06RRL : native3View.lookup (768,1092,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1092,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR06RRR : native3View.lookup (768,1092,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1092,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,1092,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 7, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,1092,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR08LLL : native3View.lookup (768,1092,4,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1092,4,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,1092,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09LLL : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR09LLL : native3View.lookup (768,1131,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1131,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR09LLR : native3View.lookup (768,1131,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1131,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,75458536021636699),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,1131,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-24477271140341506),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (768,1151,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1151,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,1151,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-24477271140341506),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR11RLR : native3View.lookup (768,1151,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1151,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,1151,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR12LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR12LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-24477271140341506),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (768,1151,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1151,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,1151,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR13LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR13LLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-27196967933712784,-24477271140341506),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR13LLR : native3View.lookup (768,1151,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,1151,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨2415889882311936,[4, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨52413451271665152,[7, 1, 8, 4, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2415889882311936,[4, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨8614126441975552,[4, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6198236559663360,[4, 2, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,1151,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,1362,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(-12916323731298583,-11839963420357035),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,1362,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B003
