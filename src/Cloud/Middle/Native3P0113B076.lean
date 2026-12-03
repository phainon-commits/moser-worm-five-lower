import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B076
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (113,1827,6,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1827,6,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00RLL : native3View.lookup (113,1827,7,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1827,7,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (113,1827,8,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1827,8,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,9518938776799473),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR00RRR : native3View.lookup (113,1827,9,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1827,9,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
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

theorem source_R00 : hybridView.lookup (113,1827,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨17782372639902976,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12039513985876992,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨18078612527569920,[10, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1394504241337600,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨7557909401964032,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6476068472485632,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨8728612768790784,[7, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (1,3) (.branch (1,1) (.branch (2,0) .done .done) .done) .done))))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (113,1828,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1828,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨17782372639902976,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12039513985876992,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨18078612527569920,[10, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1394504241337600,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨7557909401964032,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6476068472485632,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨8728612768790784,[7, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨17782372639902976,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12039513985876992,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨18078612527569920,[10, 11, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1394504241337600,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨7557909401964032,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6476068472485632,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨8728612768790784,[7, 0, 9, 2, 10, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,1828,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (113,1830,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (113,1830,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (113,1830,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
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

theorem source_R02 : hybridView.lookup (113,1830,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (113,1830,3,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,3,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (113,1830,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (113,1830,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (113,1830,6,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,6,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (113,1830,7,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,7,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (113,1830,8,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1830,8,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,1830,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (113,1835,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1835,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨52634157737634304,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨19423436300293632,[0, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,1835,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (113,1835,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1835,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨52634157737634304,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨19423436300293632,[0, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,1835,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (113,1835,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1835,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨52634157737634304,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨19423436300293632,[0, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,1835,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (113,1835,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1835,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨52634157737634304,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨19423436300293632,[0, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 7]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,1835,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (113,1836,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1836,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,1836,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,1836,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1836,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨3717054150946048,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨29680132028969216,[8, 5, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1199084907005696,[7, 0, 8, 5, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2373615490267904,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17905997908863232,[10, 11, 7, 12, 0, 9, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨635825391005696,[5, 1, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨727546017947136,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨15818338142923008,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 0 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (113,1836,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1836,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨3717054150946048,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨29680132028969216,[8, 5, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1199084907005696,[7, 0, 8, 5, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2373615490267904,[8, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17905997908863232,[10, 11, 7, 12, 0, 9, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨635825391005696,[5, 1, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨727546017947136,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨15818338142923008,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 0 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(84890853024341283,85775132743344838),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 7]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,1836,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,3537118876014220),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (113,1837,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1837,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,1837,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (113,1837,3,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1837,3,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 7]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,1837,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,3537118876014220),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (113,1838,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1838,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (113,1838,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1838,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,1838,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,3537118876014220),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (113,1838,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1838,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 7]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(0,7074237752028440),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,1838,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,1838,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (113,1838,3,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1838,3,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 7]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(68384298269608258,70742377520284405),(85775132743344838,86659412462348393),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-10225422953944712,-9687242798473938),(7479166181771014,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,1838,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B076
