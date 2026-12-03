import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B105
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (369,5699,5,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5699,5,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR00RLL : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (369,5699,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5699,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR00RRL : native3View.lookup (369,5699,7,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5699,7,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,5699,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(69563337894946331,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,5701,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨48870519714738432,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23187074323189504,[3, 6, 12, 0, 9, 7, 2, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨48870519714738432,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23187074323189504,[3, 6, 12, 0, 9, 7, 2, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 11, 3, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,73100456770960552),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨48870519714738432,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23187074323189504,[3, 6, 12, 0, 9, 7, 2, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (369,5706,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(64847179393594037,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(64847179393594037,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(64847179393594037,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(64847179393594037,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨21161145607329792,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨16562368416011008,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨14647258961086464,[6, 0, 7, 8, 10, 11]⟩,.terminal⟩,⟨⟨6134048417298944,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1537785462909952,[2, 10, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨12014987173291776,[6, 0, 7, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(64847179393594037,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,5860,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(64847179393594037,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(64847179393594037,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(64847179393594037,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(64847179393594037,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(64847179393594037,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (369,5919,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,5919,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(64847179393594037,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨25758441924639488,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨28037258316756480,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨6352552519843584,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨11909341276688384,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(64847179393594037,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨25758441924639488,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨28037258316756480,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨6352552519843584,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨11909341276688384,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,5919,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR05LL : Box := [(74279496396298625,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR05LLL : Box := [(74279496396298625,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (369,6093,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6093,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(74279496396298625,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(74279496396298625,75458536021636699),(212227132560853208,215764251436867428),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(74279496396298625,75458536021636699),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(16998104958570488,17678029156913308),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨46335245207643648,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨1278423777140992,[0, 7, 8, 11, 3, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨19924397483432192,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨2015647802428160,[4, 0, 9, 2, 8, 10, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2503879767282944,[7, 8, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,6093,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LL : Box := [(73100456770960552,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨29521364033380864,[6, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20909309789803520,[8, 11, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15291729578446336,[2, 8, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4720415273960960,[2, 8, 3, 6, 12, 0]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1614775362336256,[7, 8, 11, 3, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(73100456770960552,75458536021636699),(212227132560853208,215764251436867428),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LRL : Box := [(73100456770960552,75458536021636699),(212227132560853208,215764251436867428),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨29521364033380864,[6, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20909309789803520,[8, 11, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15291729578446336,[2, 8, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4720415273960960,[2, 8, 3, 6, 12, 0]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1614775362336256,[7, 8, 11, 3, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(73100456770960552,75458536021636699),(212227132560853208,215764251436867428),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (369,6102,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6102,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨29521364033380864,[6, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20909309789803520,[8, 11, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15291729578446336,[2, 8, 3, 6, 4, 0]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4720415273960960,[2, 8, 3, 6, 12, 0]⟩,(.cut 0 2 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1614775362336256,[7, 8, 11, 3, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,6102,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,6152,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,6152,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,6152,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR10LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,6152,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR11LLL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (369,6269,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6269,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR11LLR : native3View.lookup (369,6269,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6269,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR11LRL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR11LRR : native3View.lookup (369,6269,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6269,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,6269,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(0,7074237752028440),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 11, 3, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR12RLL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]

theorem exactR12RLL : native3View.lookup (369,6271,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6271,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR12RLR : native3View.lookup (369,6271,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6271,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def boxR12RRL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195)]

theorem exactR12RRR : native3View.lookup (369,6271,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,6271,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,6271,0,0) = some boxR12 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B105
