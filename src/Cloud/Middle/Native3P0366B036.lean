import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,7009,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨32856510953934080,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31947162635023872,[12, 0, 9, 2, 1, 11, 4]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7253920448969984,[9, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,7009,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,7019,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨30029033398540800,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4285945563215616,[12, 0, 9, 2, 3, 11, 4]⟩,(.cut 3 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28478399889782272,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9264215186389248,[9, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,7030,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨43128573701465088,[9, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8442105017192704,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2638629444117248,[12, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3527847146356224,[9, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14320438728796672,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,7031,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨43128573701465088,[9, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8442105017192704,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2638629444117248,[12, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3527847146356224,[9, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14320438728796672,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,7031,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨43128573701465088,[9, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8442105017192704,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2638629444117248,[12, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3527847146356224,[9, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14320438728796672,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,7031,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨43128573701465088,[9, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8442105017192704,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2638629444117248,[12, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3527847146356224,[9, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14320438728796672,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,28296951008113761),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,7031,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def boxR08L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def boxR08LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)) .done))) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def boxR08RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def boxR08RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

theorem exactR08RLR : native3View.lookup (366,7136,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7136,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,7534522176590839)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (366,7136,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16998104958570488,17678029156913308),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16998104958570488,17678029156913308),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(14148475504056880,15917034942063990),(16998104958570488,17678029156913308),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,7175,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def boxR10RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(15917034942063990,17685594380071100),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5381801554707742)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,7176,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(21222713256085320,24759832132099540),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR11RRL : native3View.lookup (366,7241,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7241,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,7241,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR12LRL : native3View.lookup (366,7241,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7241,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR12RRL : native3View.lookup (366,7241,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7241,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(21222713256085320,24759832132099540),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,7241,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (366,7256,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7256,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,7256,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (366,7257,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7257,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (366,7257,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7257,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,7257,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (366,7300,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,7300,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,7300,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B036
