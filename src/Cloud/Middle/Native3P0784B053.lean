import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0784B053
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00LRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR00LRR : native3View.lookup (784,10589,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10589,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (784,10589,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10589,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (784,10589,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10589,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (784,10589,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR01LLL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LLL : native3View.lookup (784,10590,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LLR : native3View.lookup (784,10590,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR01LRL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LRL : native3View.lookup (784,10590,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR01LRR : native3View.lookup (784,10590,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLL : native3View.lookup (784,10590,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (784,10590,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (784,10590,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (784,10590,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR02LLL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,0) .done .done))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR02RLL : native3View.lookup (784,10590,7,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,7,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR02RLR : native3View.lookup (784,10590,8,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,8,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (784,10590,9,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,9,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (784,10590,10,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10590,10,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (784,10590,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR03RLL : native3View.lookup (784,10662,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10662,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR03RLR : native3View.lookup (784,10662,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10662,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (784,10662,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (784,10693,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LLR : native3View.lookup (784,10693,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04LRL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (784,10693,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR04RLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (784,10693,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (784,10693,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (784,10693,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (784,10693,6,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,6,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (784,10693,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (784,10693,7,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,7,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05LLR : native3View.lookup (784,10693,8,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,8,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05LRL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (784,10693,9,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,9,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (784,10693,10,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,10,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR05RLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (784,10693,11,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,11,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (784,10693,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (784,10693,12,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,12,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (784,10693,13,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,13,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (784,10693,14,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,14,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (784,10693,15,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,15,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (784,10693,16,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,16,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (784,10693,17,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,17,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (784,10693,18,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,18,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (784,10693,19,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,19,0),boxR06RRR,exactR06RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (784,10693,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (784,10693,20,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,20,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (784,10693,21,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,21,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (784,10693,22,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,22,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (784,10693,23,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10693,23,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (784,10693,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨36222925650558208,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17766568280586240,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1679973483326976,[6, 2, 7, 10, 1, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10170569685950976,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6217556937505536,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨36222925650558208,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17766568280586240,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1679973483326976,[6, 2, 7, 10, 1, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10170569685950976,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6217556937505536,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨36222925650558208,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17766568280586240,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1679973483326976,[6, 2, 7, 10, 1, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10170569685950976,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6217556937505536,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (784,10695,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨2249613407916032,[12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5979006540588032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨49670404482977792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6425836891094016,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7732732715352064,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨2249613407916032,[12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5979006540588032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨49670404482977792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6425836891094016,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7732732715352064,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (784,10696,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10696,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨2249613407916032,[12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5979006540588032,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨49670404482977792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6425836891094016,[6, 2, 7, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨7732732715352064,[6, 2, 7, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (784,10696,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (784,10698,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (784,10698,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (784,10698,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (784,10698,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (784,10698,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (784,10698,4,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,4,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (784,10698,5,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,5,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (784,10698,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (784,10698,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10698,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (784,10698,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨28734551325499392,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24097183729873664,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15016865187622912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4208993794931968,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR12RLL : native3View.lookup (784,10702,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨28734551325499392,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24097183729873664,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15016865187622912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4208993794931968,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨28734551325499392,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24097183729873664,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15016865187622912,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4208993794931968,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (784,10702,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (784,10702,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (784,10702,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (784,10702,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (784,10702,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (784,10702,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (784,10702,5,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,5,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14RLR : native3View.lookup (784,10702,6,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(784,10702,6,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (784,10702,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨4107013925023232,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11401007008266496,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26275738354302720,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16556925651609600,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13716909098725888,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨4107013925023232,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11401007008266496,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26275738354302720,[7, 1, 8, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16556925651609600,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13716909098725888,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (0,0) .done .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (784,10704,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0784B053
