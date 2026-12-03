import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B156
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)) .done))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

theorem exactR00RRR : native3View.lookup (113,6180,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6180,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,6180,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,6182,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,6182,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (113,6187,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6187,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

theorem exactR03RRR : native3View.lookup (113,6187,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6187,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,6187,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,6187,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05RRL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (113,6192,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6192,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,6192,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (113,6243,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6243,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,6243,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,6245,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(68384298269608258,70742377520284405),(84890853024341283,91965090776369723),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,6247,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(68384298269608258,70742377520284405),(91965090776369723,99039328528398163),(8842797190035550,10611356628042660),(20397725950284586,21077650148627406),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,-1076360310941549)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,6247,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR10RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (113,6256,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6256,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨35389870877116928,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨26662450752505088,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨4712535490150400,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨3400706291804160,[3, 4, 12, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1892030626351360,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨35389870877116928,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨26662450752505088,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨4712535490150400,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨3400706291804160,[3, 4, 12, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1892030626351360,[0, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,6256,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (113,6322,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6322,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,6322,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (113,6322,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6322,1,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (113,6322,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (113,6322,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6322,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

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

theorem source_R13 : hybridView.lookup (113,6322,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨19227913356105984,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨13045321876667392,[0, 2, 3, 7]⟩,.terminal⟩,⟨⟨39784358805154560,[0, 8, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (113,6322,3,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6322,3,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (113,6322,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6322,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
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

theorem source_R14 : hybridView.lookup (113,6322,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(0,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def boxR15RLL : Box := [(71921417145622478,73100456770960552),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(71921417145622478,73100456770960552),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(71921417145622478,73100456770960552),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(71921417145622478,73100456770960552),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-13992684042240132,-13454503886769358),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (113,6403,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6403,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,6403,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B156
