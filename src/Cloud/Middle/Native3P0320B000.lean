import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0320B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,10878787173485113),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(120262041784483484,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (320,113,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(113187804032455044,120262041784483484),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(120262041784483484,127336279536511924),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (320,113,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,10878787173485113),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (320,113,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(0,14148475504056880),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (320,113,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR04LLL : native3View.lookup (320,138,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(320,138,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR04LLR : native3View.lookup (320,138,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(320,138,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 6, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (320,138,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(141484755040568805,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(0,14148475504056880),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(14148475504056880,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (320,138,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (320,178,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)) .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (320,182,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(113187804032455044,141484755040568805),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨31586132187739904,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨40471461850188032,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (320,277,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(320,277,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨31586132187739904,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨40471461850188032,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (320,277,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(141484755040568805,169781706048682566),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨342684406391808,[0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨43095681499202304,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨28619228132333824,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(0,2719696793371278),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨342684406391808,[0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨43095681499202304,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨28619228132333824,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (320,389,0,0) = some boxR09 := by native_decide
end FifthStrict.CloudMiddle.Native3P0320B000
