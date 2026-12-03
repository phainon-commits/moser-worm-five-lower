import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B607
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(367860363105478894,371397481981493114),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨10165352320093696,[8, 4, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42265500925008896,[8, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19626740792825344,[7, 1, 8, 4, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,70742377520284405),(371397481981493114,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(371397481981493114,374934600857507334),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(371397481981493114,374934600857507334),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (768,32254,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32254,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨10165352320093696,[8, 4, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42265500925008896,[8, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19626740792825344,[7, 1, 8, 4, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,32254,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨38569140797264128,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33488453240663808,[8, 4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (768,32259,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32259,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(378471719733521554,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨38569140797264128,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33488453240663808,[8, 4, 0, 2, 7, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,32259,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨38569140797264128,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33488453240663808,[8, 4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (768,32259,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32259,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,75458536021636699),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨38569140797264128,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33488453240663808,[8, 4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,32259,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨38569140797264128,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33488453240663808,[8, 4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (768,32259,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32259,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(374934600857507334,378471719733521554),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨38569140797264128,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33488453240663808,[8, 4, 0, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,32259,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(374934600857507334,382008838609535774),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(374934600857507334,378471719733521554),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (768,32274,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32274,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,32274,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(374934600857507334,382008838609535774),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(374934600857507334,378471719733521554),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,32274,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(374934600857507334,382008838609535774),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(374934600857507334,378471719733521554),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(0,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (768,32274,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32274,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,32274,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,73100456770960552),(378471719733521554,382008838609535774),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,32274,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08LLL : native3View.lookup (768,32306,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32306,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (768,32306,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32306,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨44956311046409984,[4, 0, 6, 1, 3]⟩,.terminal⟩,⟨⟨26632450223900160,[4, 0, 6, 7, 1]⟩,.terminal⟩,⟨⟨468832767617792,[4, 6, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨44956311046409984,[4, 0, 6, 1, 3]⟩,.terminal⟩,⟨⟨26632450223900160,[4, 0, 6, 7, 1]⟩,.terminal⟩,⟨⟨468832767617792,[4, 6, 7, 1, 3]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,32306,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(374934600857507334,378471719733521554),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done))) .done) .done)

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(378471719733521554,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (768,32306,2,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32306,2,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨44956311046409984,[4, 0, 6, 1, 3]⟩,.terminal⟩,⟨⟨26632450223900160,[4, 0, 6, 7, 1]⟩,.terminal⟩,⟨⟨468832767617792,[4, 6, 7, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨44956311046409984,[4, 0, 6, 1, 3]⟩,.terminal⟩,⟨⟨26632450223900160,[4, 0, 6, 7, 1]⟩,.terminal⟩,⟨⟨468832767617792,[4, 6, 7, 1, 3]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,32306,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,32345,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11LRL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (768,32345,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32345,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (768,32345,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32345,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR11RRL : native3View.lookup (768,32345,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32345,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR11RRR : native3View.lookup (768,32345,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32345,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,32345,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR12LL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR12LRL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,32345,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13LL : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨39817457609225216,[1, 8, 4, 0, 6, 7]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14499377417192960,[8, 0, 5, 2, 7, 1]⟩,.terminal⟩,⟨⟨11525322972250624,[1, 8, 4, 0, 5, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6215436039259136,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,75458536021636699),(382008838609535774,385545957485549994),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,32345,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨60946207892700928,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨11111386145227008,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (768,32354,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32354,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (768,32354,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32354,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (768,32354,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,32354,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,32354,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨60946207892700928,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨11111386145227008,[0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done) .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,32354,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B607
