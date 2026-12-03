import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B118
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR00LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR00LLL : native3View.lookup (382,15626,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,15626,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR00LLR : native3View.lookup (382,15626,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,15626,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done) .done) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,15626,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR01RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,15626,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02LRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR02RLL : native3View.lookup (382,15626,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,15626,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR02RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR02RRL : native3View.lookup (382,15626,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,15626,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(21757574346970226,27196967933712782),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨12103562720888832,[0, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨12533119955862784,[0, 1, 3, 11, 4]⟩,.terminal⟩,⟨⟨26940776004226560,[9, 3, 11, 4, 12]⟩,.terminal⟩,⟨⟨19966509031851264,[12, 9, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨513626325098496,[0, 1, 11, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,15626,3,0) = some boxR02 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B118
