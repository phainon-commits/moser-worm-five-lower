import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨38883682253852928,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨33173911784075008,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,369,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨38883682253852928,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨33173911784075008,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (113,369,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,369,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (113,369,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,369,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (113,369,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,369,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,369,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨38883682253852928,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨33173911784075008,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,369,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨38883682253852928,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨33173911784075008,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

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

theorem source_R03 : hybridView.lookup (113,369,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (113,371,9,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,9,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (113,371,10,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,10,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (113,371,11,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,11,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (113,371,12,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,12,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (113,371,13,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,13,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (113,371,14,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,14,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (113,371,15,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,371,15,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,371,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05LRL : native3View.lookup (113,373,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,373,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR05LRR : native3View.lookup (113,373,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,373,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨36028797018964224,[0, 5, 3, 1, 7]⟩,.terminal⟩,⟨⟨36028797018963712,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,373,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06LRL : native3View.lookup (113,373,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,373,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (113,373,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,373,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨36028797018964224,[0, 5, 3, 1, 7]⟩,.terminal⟩,⟨⟨36028797018963712,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,373,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,378,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (113,378,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,378,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 7, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (113,378,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,2,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,378,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,378,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (113,378,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (113,378,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (113,378,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,6,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (113,378,7,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,7,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (113,378,8,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,8,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (113,378,9,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,9,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (113,378,10,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,10,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,378,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (113,378,11,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,11,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (113,378,12,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,12,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (113,378,13,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,13,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (113,378,14,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,14,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (113,378,15,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,15,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (113,378,16,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,16,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (113,378,17,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,17,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (113,378,18,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,18,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,378,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (113,378,19,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,19,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,378,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (113,378,20,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,20,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (113,378,21,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,21,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,378,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (113,378,22,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,22,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (113,378,23,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,23,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (113,378,24,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,24,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (113,378,25,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,25,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,378,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (113,378,26,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,26,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (113,378,27,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,27,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (113,378,28,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,28,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (113,378,29,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,378,29,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,378,7,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (113,380,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,380,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,4759469388399736),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,380,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B014
