import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B374
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28875,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (768,28875,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28875,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (768,28875,7,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28875,7,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (768,28875,8,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28875,8,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (768,28875,9,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28875,9,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28875,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,28877,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,28877,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,28877,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28877,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (768,28877,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (768,28877,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (768,28877,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,4,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28877,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (768,28877,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (768,28877,6,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,6,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,28877,7,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,7,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (768,28877,8,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,8,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,28877,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (768,28877,9,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,9,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (768,28877,10,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28877,10,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,28877,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (768,28878,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,28878,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,28878,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,28878,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (768,28878,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (768,28878,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,28878,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,28878,5,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,5,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,28878,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 3, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (768,28878,6,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,6,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,28878,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (768,28878,7,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,7,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (768,28878,8,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,8,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (768,28878,9,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,9,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (768,28878,10,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28878,10,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,28878,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(0,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (768,28880,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (768,28880,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28880,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(0,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,28880,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(0,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (768,28880,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,28880,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (768,28880,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,28880,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (768,28880,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (768,28880,6,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28880,6,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,28880,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B374
