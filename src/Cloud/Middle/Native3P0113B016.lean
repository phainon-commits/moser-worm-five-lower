import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,390,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,1768559438007110),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 1, 4, 12]⟩,(.cut 4 9 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,390,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 3, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (113,390,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,390,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (113,390,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,390,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 11, 3, 1, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 11, 1, 4, 12]⟩,(.cut 4 9 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (113,390,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,390,4,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,390,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(4759469388399736,5099431487571146),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,390,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR04RRL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (113,394,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,394,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (113,394,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,394,2,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (113,394,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 3, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR05LRL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (113,394,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,394,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (113,394,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,394,4,0),boxR05LRR,exactR05LRR,hit⟩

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

def boxR05R : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 11, 3, 1, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(62489100142917890,63668139768255964),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(5099431487571146,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (113,394,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,394,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (113,394,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (113,398,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,398,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (113,398,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,398,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,398,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (113,398,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,398,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (113,398,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,398,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done))

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,398,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨43475891629582592,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19194206743000064,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4377068104740352,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3763042512066560,[7, 0, 9, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1247385048538368,[7, 0, 8, 5, 10, 3, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,398,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,406,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (113,413,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,413,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (113,413,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,413,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,413,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨13387815696243712,[5, 1, 3, 7, 12, 0]⟩,.terminal⟩,⟨⟨16540192600463616,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨25211681174772736,[7, 0, 9, 8, 5, 1]⟩,.terminal⟩,⟨⟨3969618859424256,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨2559824388173056,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨10388461318850560,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (113,415,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨13387815696243712,[5, 1, 3, 7, 12, 0]⟩,.terminal⟩,⟨⟨16540192600463616,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨25211681174772736,[7, 0, 9, 8, 5, 1]⟩,.terminal⟩,⟨⟨3969618859424256,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨2559824388173056,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨10388461318850560,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (113,415,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,415,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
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

theorem source_R12 : hybridView.lookup (113,415,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨13387815696243712,[5, 1, 3, 7, 12, 0]⟩,.terminal⟩,⟨⟨16540192600463616,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨25211681174772736,[7, 0, 9, 8, 5, 1]⟩,.terminal⟩,⟨⟨3969618859424256,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨2559824388173056,[7, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨10388461318850560,[10, 11, 7, 12, 0, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (113,415,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,415,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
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

theorem source_R13 : hybridView.lookup (113,415,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(4759469388399736,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,415,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR15LRL : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (113,420,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,420,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 1, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,420,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B016
