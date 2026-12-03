import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3677847702157517,-2152720621883098)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨68879139611767040,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨3178454426160896,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,27704,13,0) = some boxR00 := by native_decide

def boxR01 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def boxR01L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def boxR01LL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def boxR01LLL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8879972565267777),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨3093014015378944,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨68964580022548992,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨3093014015378944,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨68964580022548992,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4104577097505769,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨3093014015378944,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨68964580022548992,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,27704,17,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-410598582346920)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨2749493422872576,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨69308100615055360,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,27704,19,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-667460126086101)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨42203688504105984,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨29853905533821952,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,27704,20,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨68550353767957760,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨3507240269970176,[0, 9, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,27707,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8745523543144137),(-5439393586742557,-4079545190056918),(-2152720621883098,-1228240425350931)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,27707,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-491076106248180)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,27707,9,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3696804613997015,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨3176000300240128,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨68881593737687808,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,27707,13,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def boxR08LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8879972565267777),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨3059515940725504,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨68998078097202432,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def boxR08LLRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4123075002471245,-3137897812177172)]

def ruleR08LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08LLRL : EfficientHigh.check ruleR08LLRL boxR08LLRL = true := by decide +kernel

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRL boxR08LLRL).symm.trans geometryR08LLRL) hit

def boxR08LLRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-3137897812177172,-2152720621883098)]

def ruleR08LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR08LLRR : EfficientHigh.check ruleR08LLRR boxR08LLRR = true := by decide +kernel

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRR boxR08LLRR).symm.trans geometryR08LLRR) hit

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 8 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨3059515940725504,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨68998078097202432,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4123075002471245,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨3059515940725504,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨68998078097202432,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (768,27707,17,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-423143088892983)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨2748500980893184,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨69309093057034752,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,27707,19,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-386790032700849)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨42203520588608768,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨29854073449319168,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,27707,20,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-9687242798473938,-8731909701902551),(-4079545190056918,-2719696793371279),(-2152720621883098,-1209711535620018)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,27709,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-598488038224877)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,27709,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3665974051811947,-2152720621883098)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨3177172052664064,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨68880421985263872,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,27709,7,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def boxR14LL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def boxR14LLL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8879972565267777),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨2856958591393280,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨69200635446534656,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit

def boxR14LLR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def boxR14LLRL : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-4085624509121913,-3119172565502506)]

def ruleR14LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14LLRL : EfficientHigh.check ruleR14LLRL boxR14LLRL = true := by decide +kernel

theorem areaR14LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRL boxR14LLRL).symm.trans geometryR14LLRL) hit

def boxR14LLRR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9418152720738551),(-1359848396685640,0),(-3119172565502506,-2152720621883098)]

def ruleR14LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR14LLRR : EfficientHigh.check ruleR14LLRR boxR14LLRR = true := by decide +kernel

theorem areaR14LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRR boxR14LLRR).symm.trans geometryR14LLRR) hit

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLR 8 hit with left | right
  · exact areaR14LLRL p w left
  · exact areaR14LLRR p w right

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9418152720738551,-9149062643003164),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨2856958591393280,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨69200635446534656,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4085624509121913,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨2856958591393280,[2, 1, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨69200635446534656,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (768,27709,10,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-534935402011246)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨2748004962138880,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨69309589075789056,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,27709,11,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B030
