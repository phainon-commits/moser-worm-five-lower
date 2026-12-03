import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (334,856,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,856,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨39094494556456704,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32963099481471232,[7, 0, 8, 3, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (334,856,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,856,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨39094494556456704,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32963099481471232,[7, 0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (334,856,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,856,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨39094494556456704,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32963099481471232,[7, 0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (334,856,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (334,856,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,856,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨39094494556456704,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32963099481471232,[7, 0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (334,856,4,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,856,4,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨39094494556456704,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32963099481471232,[7, 0, 8, 3, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,856,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR02LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,863,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,864,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,865,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR05LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR05RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR05RLL : native3View.lookup (334,865,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,865,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1359848396685640,-1019886297514230),(8610882487532388,9149062643003162),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (334,865,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR06LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,2152720621883097)]

def boxR06RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,1076360310941548)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 10 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,866,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR07RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR07RLL : native3View.lookup (334,866,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,866,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(6996342021120065,7534522176590839),(-1019886297514230,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,866,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(0,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(0,3537118876014220),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,867,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR09L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def boxR09LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR09LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(10611356628042660,14148475504056880),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,867,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,14148475504056880),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(3537118876014219,4716158501352293),(127336279536511924,128220559255515479),(10611356628042660,14148475504056880),(3399620991714097,4079545190056917),(6996342021120065,7534522176590839),(-1359848396685640,-679924198342820),(8610882487532388,9149062643003162),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,867,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12, 9]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (334,872,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,872,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (334,872,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,872,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,872,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (334,872,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,872,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,872,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (334,878,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,878,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (334,878,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,878,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (334,878,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,878,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (334,878,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,878,3,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (334,878,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (334,879,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,879,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (334,879,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,879,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (334,879,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,879,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,879,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (334,879,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,879,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (334,879,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,879,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (334,879,5,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,879,5,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,879,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B023
