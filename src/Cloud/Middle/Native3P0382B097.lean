import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B097
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (382,10855,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (382,10855,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR00RRR : native3View.lookup (382,10855,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,10855,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (382,10855,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 6, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (0,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,10855,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (382,10855,5,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,5,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02LRL : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (382,10855,6,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,6,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (382,10855,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR02RRL : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨38059669524280064,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨31208974017359360,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2788950496288512,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (382,10855,8,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10855,8,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (382,10855,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (382,10857,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10857,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (382,10857,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10857,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 5, 6, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,10857,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (382,10857,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10857,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 5, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (382,10857,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10857,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 5, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (382,10857,4,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10857,4,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (382,10857,5,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10857,5,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,10857,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,3399620991714097),(2152720621883097,3229080932824645)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,3399620991714097),(2152720621883097,3229080932824645)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,10863,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,10868,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,10868,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR08LL : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (0,3) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 5, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,11790396253380733),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,10868,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,15069044353181679),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(15069044353181679,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,10868,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR10RL : Box := [(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR10RLL : Box := [(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(11790396253380733,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 11, 6, 4]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,10870,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def boxR11LLL : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 5, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,3229080932824645)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,10870,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR12LLR : native3View.lookup (382,10882,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (382,10882,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR12RLR : native3View.lookup (382,10882,4,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,4,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR12RRR : native3View.lookup (382,10882,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,10882,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR13LLR : native3View.lookup (382,10882,6,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,6,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (382,10882,7,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,7,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR13RLR : native3View.lookup (382,10882,8,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,8,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨85589887938048,[2, 10, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991636513428736,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨2927323405674240,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨38053044230886912,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(0,4305441243766194)]

theorem exactR13RRR : native3View.lookup (382,10882,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10882,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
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

theorem source_R13 : hybridView.lookup (382,10882,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,159170349420639905),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨7879895611452928,[10, 1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28232161956526336,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19033518784480256,[10, 1, 5, 6, 7, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5267273161112320,[7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11644744524356096,[8, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR14LLR : native3View.lookup (382,10907,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10907,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨7879895611452928,[10, 1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28232161956526336,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19033518784480256,[10, 1, 5, 6, 7, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5267273161112320,[7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11644744524356096,[8, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(15069044353181679,17221764975064777),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨7879895611452928,[10, 1, 6, 7, 12, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28232161956526336,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19033518784480256,[10, 1, 5, 6, 7, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5267273161112320,[7, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11644744524356096,[8, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,10907,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨49920284043092992,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨22101194333587200,[8, 1, 3, 6, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨256,[0, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36115661247488,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR15RLL : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨49920284043092992,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨22101194333587200,[8, 1, 3, 6, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨256,[0, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36115661247488,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR15RLR : native3View.lookup (382,10910,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10910,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR15RRL : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨49920284043092992,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨22101194333587200,[8, 1, 3, 6, 4, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨256,[0, 2, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36115661247488,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (382,10910,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10910,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,10910,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B097
