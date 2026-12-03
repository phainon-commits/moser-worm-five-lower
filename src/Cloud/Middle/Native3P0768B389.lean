import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B389
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,28978,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28978,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28978,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR01RRL : native3View.lookup (768,28978,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28978,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28978,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR02RLL : native3View.lookup (768,28978,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28978,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR02RRL : native3View.lookup (768,28978,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28978,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,28978,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,28979,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (768,28979,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28979,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28979,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,28979,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,28979,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06LRL : native3View.lookup (768,28979,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (768,28979,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06RRL : native3View.lookup (768,28979,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (768,28979,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR07LLL : native3View.lookup (768,28979,6,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,6,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (768,28979,7,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,7,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR07RLL : native3View.lookup (768,28979,8,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28979,8,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,28979,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR08RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(12379916066049770,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,28981,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR09LLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR09LLL : native3View.lookup (768,28981,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28981,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(8842797190035550,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (768,28981,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28981,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,28981,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR10LLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(12379916066049770,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-14278408165199213,-13938446066027803),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,28981,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR11LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR11LLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2719696793371279,-2039772595028460),(-4305441243766195,-3229080932824647)]

theorem exactR11LLL : native3View.lookup (768,28983,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28983,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,12379916066049770),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2039772595028460,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(12379916066049770,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,28983,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13938446066027803,-13598483966856393),(-11301783264886261,-11032693187150874),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28983,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,28985,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28985,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,28985,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28985,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,28985,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR14RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (768,28985,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28985,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,28985,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,28985,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28985,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,28985,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B389
