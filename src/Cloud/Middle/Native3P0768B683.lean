import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B683
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨10539592648033792,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27982216859274240,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6799971519787008,[2, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18876637082966016,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7859175927866880,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR00RRL : native3View.lookup (768,35102,7,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35102,7,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,35102,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨10539592648033792,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27982216859274240,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6799971519787008,[2, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18876637082966016,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7859175927866880,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR01RLL : native3View.lookup (768,35102,8,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35102,8,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR01RRL : native3View.lookup (768,35102,9,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35102,9,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,35102,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-4305441243766195,-3229080932824647)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-4305441243766195,-3229080932824647)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-4305441243766195,-3229080932824647)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,35104,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR03LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR03LLL : native3View.lookup (768,35104,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (768,35104,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR03LRL : native3View.lookup (768,35104,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (768,35104,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2690900777353873)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,35104,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2690900777353873)]

theorem exactR03RRL : native3View.lookup (768,35104,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (768,35104,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,35104,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

theorem exactR04LLL : native3View.lookup (768,35104,7,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,7,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

theorem exactR04LRL : native3View.lookup (768,35104,8,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,8,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR04RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

theorem exactR04RRL : native3View.lookup (768,35104,9,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35104,9,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,6189958033024885),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,35104,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR05LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR05LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR05LLL : native3View.lookup (768,35106,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR05LLR : native3View.lookup (768,35106,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR05LRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR05LRR : native3View.lookup (768,35106,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,35106,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR06LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (768,35106,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (768,35106,4,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,4,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR06LRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (768,35106,5,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,5,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (768,35106,6,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,6,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 0 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,35106,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR07LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR07LLL : native3View.lookup (768,35106,7,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,7,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR07LLR : native3View.lookup (768,35106,8,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,8,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR07RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def boxR07RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR07RLL : native3View.lookup (768,35106,9,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,9,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

theorem exactR07RLR : native3View.lookup (768,35106,10,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,10,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,35106,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,35106,11,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,11,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,35106,12,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,12,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08LRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (768,35106,13,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,13,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (768,35106,14,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,14,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (768,35106,15,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,15,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (768,35106,16,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,16,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

def boxR08RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (768,35106,17,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,17,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,35106,18,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35106,18,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,35106,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨33415952075013632,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨17737095497251840,[6, 2, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨19330375528043008,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨1574170937619456,[6, 2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def boxR09RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

theorem exactR09RLL : native3View.lookup (768,35108,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35108,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

theorem exactR09RLR : native3View.lookup (768,35108,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35108,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨33415952075013632,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨17737095497251840,[6, 2, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨19330375528043008,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨1574170937619456,[6, 2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,35108,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-9149062643003164),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨33415952075013632,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨17737095497251840,[6, 2, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨19330375528043008,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨1574170937619456,[6, 2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def boxR10RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-10225422953944712),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

theorem exactR10RLL : native3View.lookup (768,35108,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35108,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

theorem exactR10RLR : native3View.lookup (768,35108,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35108,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨33415952075013632,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨17737095497251840,[6, 2, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨19330375528043008,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨1574170937619456,[6, 2, 1, 11, 3, 12, 0]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,35108,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-8159090380113836,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-8159090380113836,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨30357541148916480,[9, 6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15051337084042496,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9944436110681856,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9214225951865088,[2, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7490053742422016,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-8159090380113836,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨30357541148916480,[9, 6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15051337084042496,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9944436110681856,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9214225951865088,[2, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7490053742422016,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,35111,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨27627117744971776,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal)))⟩,⟨⟨25380241835138560,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11367369263649792,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3087334245761792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2764163204559104,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1831367743846912,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR12RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨27627117744971776,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal)))⟩,⟨⟨25380241835138560,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11367369263649792,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3087334245761792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2764163204559104,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1831367743846912,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR12RLR : native3View.lookup (768,35127,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35127,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨27627117744971776,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal)))⟩,⟨⟨25380241835138560,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11367369263649792,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3087334245761792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2764163204559104,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1831367743846912,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,35127,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨27627117744971776,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal)))⟩,⟨⟨25380241835138560,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11367369263649792,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3087334245761792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2764163204559104,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1831367743846912,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨27627117744971776,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal)))⟩,⟨⟨25380241835138560,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11367369263649792,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3087334245761792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2764163204559104,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1831367743846912,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,35127,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35127,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨27627117744971776,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal)))⟩,⟨⟨25380241835138560,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11367369263649792,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3087334245761792,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2764163204559104,[6, 2, 7, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1831367743846912,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,35127,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,70742377520284405),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨50711502827417088,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10775158693783552,[9, 6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10570932516727296,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,35128,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,35128,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35128,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨50711502827417088,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10775158693783552,[9, 6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10570932516727296,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done) .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,68384298269608258),(346637649849393573,348406209287400683),(8842797190035550,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨50711502827417088,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10775158693783552,[9, 6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10570932516727296,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨50711502827417088,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10775158693783552,[9, 6, 2, 7, 10, 1, 11, 3, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10570932516727296,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,35128,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B683
