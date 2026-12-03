import Dec03.DirectRoute
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.MixedMoreP0382R00
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6119317785085375),(6458161865649291,7534522176590839)]

def boxWholeL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6119317785085375),(6458161865649291,7534522176590839)]

def boxWholeLL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,7534522176590839)]

def boxWholeLLL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]

def boxWholeLLLL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,14958332363542030),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]

def ruleWholeLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryWholeLLLL : EfficientHigh.check ruleWholeLLLL boxWholeLLLL = true := by decide +kernel

theorem areaWholeLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLL boxWholeLLLL).symm.trans geometryWholeLLLL) hit

def boxWholeLLLR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]

def boxWholeLLLRL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]

def boxWholeLLLRLL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6996342021120065)]

def boxWholeLLLRLLL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6727251943384678)]

def boxWholeLLLRLLLL : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,9687242798473936),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6727251943384678)]

def ruleWholeLLLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryWholeLLLRLLLL : EfficientHigh.check ruleWholeLLLRLLLL boxWholeLLLRLLLL = true := by decide +kernel

theorem areaWholeLLLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLLLL boxWholeLLLRLLLL).symm.trans geometryWholeLLLRLLLL) hit

def boxWholeLLLRLLLR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6458161865649291,6727251943384678)]

def ruleWholeLLLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLLRLLLR : EfficientHigh.check ruleWholeLLLRLLLR boxWholeLLLRLLLR = true := by decide +kernel

theorem areaWholeLLLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLLLR boxWholeLLLRLLLR).symm.trans geometryWholeLLLRLLLR) hit

theorem areaWholeLLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLRLLL 4 hit with left | right
  · exact areaWholeLLLRLLLL p w left
  · exact areaWholeLLLRLLLR p w right

def boxWholeLLLRLLR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5609374636328260),(6727251943384678,6996342021120065)]

def ruleWholeLLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done

theorem geometryWholeLLLRLLR : EfficientHigh.check ruleWholeLLLRLLR boxWholeLLLRLLR = true := by decide +kernel

theorem areaWholeLLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLLR boxWholeLLLRLLR).symm.trans geometryWholeLLLRLLR) hit

theorem areaWholeLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLRLL 8 hit with left | right
  · exact areaWholeLLLRLLL p w left
  · exact areaWholeLLLRLLR p w right

def boxWholeLLLRLR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,15917034942063990),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5609374636328260,5779355685913965),(6458161865649291,6996342021120065)]

def ruleWholeLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done

theorem geometryWholeLLLRLR : EfficientHigh.check ruleWholeLLLRLR boxWholeLLLRLR = true := by decide +kernel

theorem areaWholeLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRLR boxWholeLLLRLR).symm.trans geometryWholeLLLRLR) hit

theorem areaWholeLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLRL 7 hit with left | right
  · exact areaWholeLLLRLL p w left
  · exact areaWholeLLLRLR p w right

def boxWholeLLLRR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(15917034942063990,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6458161865649291,6996342021120065)]

def ruleWholeLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done

theorem geometryWholeLLLRR : EfficientHigh.check ruleWholeLLLRR boxWholeLLLRR = true := by decide +kernel

theorem areaWholeLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLRR boxWholeLLLRR).symm.trans geometryWholeLLLRR) hit

theorem areaWholeLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLLR 2 hit with left | right
  · exact areaWholeLLLRL p w left
  · exact areaWholeLLLRR p w right

theorem areaWholeLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLL 5 hit with left | right
  · exact areaWholeLLLL p w left
  · exact areaWholeLLLR p w right

def boxWholeLLR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,5779355685913965),(6996342021120065,7534522176590839)]

def ruleWholeLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done

theorem geometryWholeLLR : EfficientHigh.check ruleWholeLLR boxWholeLLR = true := by decide +kernel

theorem areaWholeLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLR boxWholeLLR).symm.trans geometryWholeLLR) hit

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLL 8 hit with left | right
  · exact areaWholeLLL p w left
  · exact areaWholeLLR p w right

def boxWholeLR : Box := [(0,589519812669036),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5779355685913965,6119317785085375),(6458161865649291,7534522176590839)]

def ruleWholeLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done

theorem geometryWholeLR : EfficientHigh.check ruleWholeLR boxWholeLR = true := by decide +kernel

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLR boxWholeLR).symm.trans geometryWholeLR) hit

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 7 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(589519812669036,1179039625338073),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(5439393586742556,6119317785085375),(6458161865649291,7534522176590839)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 3, 11]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 0 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : tailAdaptiveView.lookup (382,15436,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.MixedMoreP0382R00
