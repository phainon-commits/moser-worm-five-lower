import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,2124,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01LLL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (382,2125,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2125,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR01RRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR01RRL : native3View.lookup (382,2125,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2125,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,2125,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LLL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (382,2125,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2125,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02LRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (382,2125,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2125,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (382,2125,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2125,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR02RRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (382,2125,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2125,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,2125,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03RL : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RLL : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (382,2145,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2145,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (2,1) .done .done) .done))))

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 11, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,2145,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04RLL : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (382,2145,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2145,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 3, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (382,2145,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (382,2163,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2163,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,3537118876014220),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,2163,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06LL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (382,2163,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2163,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,2163,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07LLL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (382,2167,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2167,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (382,2167,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2167,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR07LRL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,2167,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08LLL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (382,2167,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2167,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done) .done) .done))

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,9687242798473936),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,2167,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨289088002150912,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨38266711803694336,[4, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3077152890023936,[6, 4, 7, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨29828318033650176,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨596323308408576,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR09LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (382,2219,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2219,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨289088002150912,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨38266711803694336,[4, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3077152890023936,[6, 4, 7, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨29828318033650176,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨596323308408576,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨289088002150912,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨38266711803694336,[4, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3077152890023936,[6, 4, 7, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨29828318033650176,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨596323308408576,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,2219,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨289088002150912,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨38266711803694336,[4, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3077152890023936,[6, 4, 7, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨29828318033650176,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨596323308408576,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (382,2219,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2219,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨289088002150912,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨38266711803694336,[4, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3077152890023936,[6, 4, 7, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨29828318033650176,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨596323308408576,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨289088002150912,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨38266711803694336,[4, 0, 9, 2, 8, 3, 10, 1, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3077152890023936,[6, 4, 7, 0, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨29828318033650176,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨596323308408576,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,2219,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR11RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR11RRL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (382,2220,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2220,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,2220,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (382,2220,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2220,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,2220,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR13LL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR13LRL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (382,2220,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2220,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR13RRL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (382,2220,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2220,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,2220,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (382,2220,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2220,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,2220,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(0,3537118876014220),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨43086760023364096,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22620926241101056,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6349907773462784,[7, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR15RL : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR15RLL : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨43086760023364096,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22620926241101056,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6349907773462784,[7, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (382,2232,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2232,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨43086760023364096,[7, 0, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22620926241101056,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6349907773462784,[7, 0, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)) .done) .done)))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,2232,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B009
