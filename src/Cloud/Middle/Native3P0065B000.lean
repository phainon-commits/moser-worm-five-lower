import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0065B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (65,196,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,196,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨31586132187739904,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨40471461850188032,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (65,196,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨31586132187739904,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨40471461850188032,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (65,196,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (65,196,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,196,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨31586132187739904,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨40471461850188032,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (65,196,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨12700683545096704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨28000694736581632,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨3120108908092928,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨6908483972955392,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨21327622875201280,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (65,206,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,206,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (65,206,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,206,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨12700683545096704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨28000694736581632,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨3120108908092928,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨6908483972955392,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨21327622875201280,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (65,206,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,206,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (65,206,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,206,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (65,206,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨12700683545096704,[0, 8, 5, 1, 7]⟩,.terminal⟩,⟨⟨28000694736581632,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨3120108908092928,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨6908483972955392,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨21327622875201280,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (65,206,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,206,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (65,206,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,206,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (65,206,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RRL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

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

theorem source_R05 : hybridView.lookup (65,236,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(56593902016227522,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LLL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (65,236,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,61310060517579817),(56593902016227522,70742377520284402),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (65,236,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RLR : native3View.lookup (65,236,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (65,236,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (65,236,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LLR : native3View.lookup (65,236,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LRR : native3View.lookup (65,236,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,6,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (65,236,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LLL : native3View.lookup (65,236,7,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,7,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (65,236,8,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,8,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RLL : native3View.lookup (65,236,9,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,9,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RLR : native3View.lookup (65,236,10,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,10,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RRL : native3View.lookup (65,236,11,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,11,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (65,236,12,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,236,12,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (65,236,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR09LL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR09LLL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 3, 4, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR09LRL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

theorem exactR09LRR : native3View.lookup (65,313,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,313,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR09RL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR09RLL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 3, 4, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR09RRL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

theorem exactR09RRR : native3View.lookup (65,313,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,313,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (65,313,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 5, 1, 3, 4, 0]⟩,(.cut 3 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR10LRL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR10RL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 5, 1, 3, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR10RRL : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(56593902016227524,66026219018932111),(56593902016227522,84890853024341283),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (65,313,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR11LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

theorem exactR11LRR : native3View.lookup (65,313,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,313,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR11RLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 3, 4, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR11RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

theorem exactR11RRR : native3View.lookup (65,313,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,313,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (65,313,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR12LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR12LLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 5, 1, 3, 11, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR12LRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR12RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR12RLL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR12RRL : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(28296951008113761,56593902016227522),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

theorem exactR12RRR : native3View.lookup (65,313,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,313,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (65,313,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RLL : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RLR : native3View.lookup (65,366,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,366,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (65,366,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RLL : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR14RLL : native3View.lookup (65,366,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,366,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR14RLR : native3View.lookup (65,366,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,366,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,61310060517579817),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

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

theorem source_R14 : hybridView.lookup (65,366,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15RLL : native3View.lookup (65,367,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,367,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15RLR : native3View.lookup (65,367,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,367,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (65,367,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0065B000
