import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12578597669342164,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10099557072134901,-9195489350841799),(-5439393586742557,-4079545190056918),(-2152720621883098,-1590513582256316)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,27584,13,0) = some boxR00 := by native_decide

def boxR01 : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01L : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9283607681870858),(-12918559768513574,-12238635570170754),(-10763603109415486,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01LL : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9283607681870858),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9418152720738551,-9283607681870858),(-12918559768513574,-12238635570170754),(-10505242767720316,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RL : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLL : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLLL : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-5439393586742557,-4759469388399738),(-3229080932824647,-2273705322272778)]

def ruleR01RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RLLL : EfficientHigh.check ruleR01RLLL boxR01RLLL = true := by decide +kernel

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLL boxR01RLLL).symm.trans geometryR01RLLL) hit

def boxR01RLLR : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLLRL : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9216335162437011),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLLRL : EfficientHigh.check ruleR01RLLRL boxR01RLLRL = true := by decide +kernel

theorem areaR01RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRL boxR01RLLRL).symm.trans geometryR01RLLRL) hit

def boxR01RLLRR : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLLRRL : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10634422938567901),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLLRRL : EfficientHigh.check ruleR01RLLRRL boxR01RLLRRL = true := by decide +kernel

theorem areaR01RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRL boxR01RLLRRL).symm.trans geometryR01RLLRRL) hit

def boxR01RLLRRR : Box := [(71921417145622478,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLLRRRL : Box := [(71921417145622478,72216177051956996),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLLRRRL : EfficientHigh.check ruleR01RLLRRRL boxR01RLLRRRL = true := by decide +kernel

theorem areaR01RLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRRL boxR01RLLRRRL).symm.trans geometryR01RLLRRRL) hit

def boxR01RLLRRRR : Box := [(72216177051956996,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLLRRRRL : Box := [(72216177051956996,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2751393127548713)]

def ruleR01RLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLLRRRRL : EfficientHigh.check ruleR01RLLRRRRL boxR01RLLRRRRL = true := by decide +kernel

theorem areaR01RLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRRRL boxR01RLLRRRRL).symm.trans geometryR01RLLRRRRL) hit

def boxR01RLLRRRRR : Box := [(72216177051956996,72510936958291515),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-2751393127548713,-2273705322272778)]

def ruleR01RLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLLRRRRR : EfficientHigh.check ruleR01RLLRRRRR boxR01RLLRRRRR = true := by decide +kernel

theorem areaR01RLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRRRR boxR01RLLRRRRR).symm.trans geometryR01RLLRRRRR) hit

theorem areaR01RLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRRRR 8 hit with left | right
  · exact areaR01RLLRRRRL p w left
  · exact areaR01RLLRRRRR p w right

theorem areaR01RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRRR 0 hit with left | right
  · exact areaR01RLLRRRL p w left
  · exact areaR01RLLRRRR p w right

theorem areaR01RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRR 6 hit with left | right
  · exact areaR01RLLRRL p w left
  · exact areaR01RLLRRR p w right

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLR 4 hit with left | right
  · exact areaR01RLLRL p w left
  · exact areaR01RLLRR p w right

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 7 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(72510936958291515,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRL : Box := [(72510936958291515,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-5439393586742557,-4759469388399738),(-3229080932824647,-2273705322272778)]

def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := by decide +kernel

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit

def boxR01RLRR : Box := [(72510936958291515,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRRL : Box := [(72510936958291515,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9216335162437011),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRRL : EfficientHigh.check ruleR01RLRRL boxR01RLRRL = true := by decide +kernel

theorem areaR01RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRL boxR01RLRRL).symm.trans geometryR01RLRRL) hit

def boxR01RLRRR : Box := [(72510936958291515,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRRRL : Box := [(72510936958291515,72805696864626033),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRRRLL : Box := [(72510936958291515,72805696864626033),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10634422938567901),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRRRLL : EfficientHigh.check ruleR01RLRRRLL boxR01RLRRRLL = true := by decide +kernel

theorem areaR01RLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRLL boxR01RLRRRLL).symm.trans geometryR01RLRRRLL) hit

def boxR01RLRRRLR : Box := [(72510936958291515,72805696864626033),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRRRLRL : Box := [(72510936958291515,72805696864626033),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2751393127548713)]

def ruleR01RLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLRRRLRL : EfficientHigh.check ruleR01RLRRRLRL boxR01RLRRRLRL = true := by decide +kernel

theorem areaR01RLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRLRL boxR01RLRRRLRL).symm.trans geometryR01RLRRRLRL) hit

def boxR01RLRRRLRR : Box := [(72510936958291515,72805696864626033),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-2751393127548713,-2273705322272778)]

def ruleR01RLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRRRLRR : EfficientHigh.check ruleR01RLRRRLRR boxR01RLRRRLRR = true := by decide +kernel

theorem areaR01RLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRLRR boxR01RLRRRLRR).symm.trans geometryR01RLRRRLRR) hit

theorem areaR01RLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRRRLR 8 hit with left | right
  · exact areaR01RLRRRLRL p w left
  · exact areaR01RLRRRLRR p w right

theorem areaR01RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRRRL 6 hit with left | right
  · exact areaR01RLRRRLL p w left
  · exact areaR01RLRRRLR p w right

def boxR01RLRRRR : Box := [(72805696864626033,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRRRRL : Box := [(72805696864626033,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10763603109415486,-10634422938567901),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRRRRL : EfficientHigh.check ruleR01RLRRRRL boxR01RLRRRRL = true := by decide +kernel

theorem areaR01RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRRL boxR01RLRRRRL).symm.trans geometryR01RLRRRRL) hit

def boxR01RLRRRRR : Box := [(72805696864626033,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2273705322272778)]

def boxR01RLRRRRRL : Box := [(72805696864626033,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-3229080932824647,-2751393127548713)]

def ruleR01RLRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRRRRRL : EfficientHigh.check ruleR01RLRRRRRL boxR01RLRRRRRL = true := by decide +kernel

theorem areaR01RLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRRRL boxR01RLRRRRRL).symm.trans geometryR01RLRRRRRL) hit

def boxR01RLRRRRRR : Box := [(72805696864626033,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9216335162437011,-9149062643003164),(-12918559768513574,-12238635570170754),(-10634422938567901,-10505242767720316),(-4759469388399738,-4079545190056918),(-2751393127548713,-2273705322272778)]

def ruleR01RLRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRRRRRR : EfficientHigh.check ruleR01RLRRRRRR boxR01RLRRRRRR = true := by decide +kernel

theorem areaR01RLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRRRRRR boxR01RLRRRRRR).symm.trans geometryR01RLRRRRRR) hit

theorem areaR01RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRRRRR 8 hit with left | right
  · exact areaR01RLRRRRRL p w left
  · exact areaR01RLRRRRRR p w right

theorem areaR01RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRRRR 6 hit with left | right
  · exact areaR01RLRRRRL p w left
  · exact areaR01RLRRRRR p w right

theorem areaR01RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRRR 0 hit with left | right
  · exact areaR01RLRRRL p w left
  · exact areaR01RLRRRR p w right

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRR 4 hit with left | right
  · exact areaR01RLRRL p w left
  · exact areaR01RLRRR p w right

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 7 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(71921417145622478,73100456770960552),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9283607681870858,-9149062643003164),(-12918559768513574,-12238635570170754),(-10505242767720316,-10246882426025146),(-5439393586742557,-4079545190056918),(-3229080932824647,-2273705322272778)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,27586,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12578597669342164,-12238635570170754),(-9459472346599749,-9149062643003164),(-13056406576412076,-12238635570170754),(-10677811337953929,-10225422953944712),(-3913997011066436,-2719696793371279),(-2152720621883098,-1788789419738899)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,27586,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9944480482853995),(-1359848396685640,0),(-2152720621883098,-1300855024590772)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨26642529567708416,[6, 2, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨45415064470219520,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,27590,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9609556785765707,-9149062643003164),(-14884358577934650,-13598483966856393),(-10763603109415486,-10130863214440619),(-2719696793371279,-1359848396685640),(-2152720621883098,-1549801762200827)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,27591,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9486766322069435,-9149062643003164),(-12027779377489073,-10878787173485114),(-10063612582500962,-9302566215006220),(-5439393586742557,-4079545190056918),(-2152720621883098,-1681924404900950)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,27591,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10491893377848850,-8952511864321846),(-4079545190056918,-2719696793371279),(-2152720621883098,-1369012861639367)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,27591,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9659185012507449,-9149062643003164),(-14797300033969906,-13598483966856393),(-10763603109415486,-10194676699144667),(-2719696793371279,-1359848396685640),(-3461245456783267,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,27593,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9612128521296921,-9149062643003164),(-14710263827859314,-13598483966856393),(-10763603109415486,-10215507829005092),(-2719696793371279,-1359848396685640),(-2152720621883098,-1629988893998114)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,27593,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-9196403761710140),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,27593,8,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9416398478611697,-9149062643003164),(-11656416155095803,-10878787173485114),(-9811609882327759,-9461232713622095),(-5079529315205860,-4079545190056918),(-2152720621883098,-1829585547179413)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,27593,10,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10331404542679756,-9047272644513304),(-4079545190056918,-2719696793371279),(-2152720621883098,-1463773641830825)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (768,27593,11,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10354135110719020,-8978046913921067),(-2719696793371279,-1359848396685640),(-2152720621883098,-1424628353869721)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,27593,21,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12918559768513574),(-10763603109415486,-10242332709537591),(-2719696793371279,-1723951276047631),(-3015365314667556,-2325080945669939)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,27595,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9685733912454783,-9149062643003164),(-13598483966856393,-12918559768513574),(-10763603109415486,-10257556317429984),(-1359848396685640,-236390701848945),(-2834895629247684,-2152720621883098)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,27595,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-11558711371827934,-10878787173485114),(-10763603109415486,-10368408278946052),(-1359848396685640,-205679755269980),(-3952572323458700,-3229080932824647)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,27604,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B028
