import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B112
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (113,3646,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (113,3646,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (113,3646,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,3646,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (113,3646,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (113,3646,3,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,3,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (113,3646,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (113,3646,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR02RRR : native3View.lookup (113,3646,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3646,6,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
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

theorem source_R02 : hybridView.lookup (113,3646,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,3646,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,63668139768255964),(95502209652383943,99039328528398163),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R04 : hybridView.lookup (113,3646,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR05L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR05LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR05RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR05RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR05RLL : native3View.lookup (113,3651,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3651,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR05RLR : native3View.lookup (113,3651,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3651,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR05RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR05RRL : native3View.lookup (113,3651,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3651,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR05RRR : native3View.lookup (113,3651,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3651,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,3651,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR06RL : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR06RRL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR06RRL : native3View.lookup (113,3651,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3651,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,3651,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07LLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨35371025209075712,[3, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨6457851615676416,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨17030885908832256,[3, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨12253066501816576,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨944764802526976,[3, 7, 12, 0, 9, 8, 2]⟩,.terminal⟩] (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done))) .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR07LLR : native3View.lookup (113,3653,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3653,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07LRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨35371025209075712,[3, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨6457851615676416,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨17030885908832256,[3, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨12253066501816576,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨944764802526976,[3, 7, 12, 0, 9, 8, 2]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR07LRR : native3View.lookup (113,3653,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3653,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨35371025209075712,[3, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨6457851615676416,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨17030885908832256,[3, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨12253066501816576,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨944764802526976,[3, 7, 12, 0, 9, 8, 2]⟩,.terminal⟩] (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR07RLR : native3View.lookup (113,3653,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3653,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨35371025209075712,[3, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨6457851615676416,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨17030885908832256,[3, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨12253066501816576,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨944764802526976,[3, 7, 12, 0, 9, 8, 2]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]

theorem exactR07RRR : native3View.lookup (113,3653,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3653,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,3653,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨25711717251356160,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21582209096648704,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15552509653166080,[12, 0, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4986106180998400,[12, 0, 9, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4225051855758592,[1, 4, 12, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR08LLR : native3View.lookup (113,3655,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3655,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08LRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨25711717251356160,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21582209096648704,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15552509653166080,[12, 0, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4986106180998400,[12, 0, 9, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4225051855758592,[1, 4, 12, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR08LRR : native3View.lookup (113,3655,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3655,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨25711717251356160,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21582209096648704,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15552509653166080,[12, 0, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4986106180998400,[12, 0, 9, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4225051855758592,[1, 4, 12, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR08RLR : native3View.lookup (113,3655,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3655,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR08RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨25711717251356160,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21582209096648704,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15552509653166080,[12, 0, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4986106180998400,[12, 0, 9, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4225051855758592,[1, 4, 12, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR08RRR : native3View.lookup (113,3655,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3655,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,3655,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨25711717251356160,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21582209096648704,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15552509653166080,[12, 0, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4986106180998400,[12, 0, 9, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4225051855758592,[1, 4, 12, 0, 8, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09RL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR09RLL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨25711717251356160,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21582209096648704,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15552509653166080,[12, 0, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4986106180998400,[12, 0, 9, 2, 10, 3, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4225051855758592,[1, 4, 12, 0, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR09RLR : native3View.lookup (113,3655,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3655,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,3655,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨19187377939527680,[7, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16795943980161536,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14032818212648192,[12, 0, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10445262467560960,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10245818431330816,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨1350373006698752,[7, 12, 0, 8, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10LRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR10LRR : native3View.lookup (113,3658,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3658,0,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10RL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨19187377939527680,[7, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16795943980161536,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14032818212648192,[12, 0, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10445262467560960,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10245818431330816,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨1350373006698752,[7, 12, 0, 8, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR10RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR10RRR : native3View.lookup (113,3658,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3658,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (113,3658,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨19187377939527680,[7, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16795943980161536,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14032818212648192,[12, 0, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10445262467560960,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10245818431330816,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨1350373006698752,[7, 12, 0, 8, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11LRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11LRL : native3View.lookup (113,3658,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3658,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11LRR : native3View.lookup (113,3658,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3658,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11RL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨19187377939527680,[7, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16795943980161536,[12, 0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14032818212648192,[12, 0, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10445262467560960,[12, 0, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10245818431330816,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨1350373006698752,[7, 12, 0, 8, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR11RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11RRL : native3View.lookup (113,3658,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3658,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR11RRR : native3View.lookup (113,3658,5,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3658,5,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,3658,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,3661,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13LLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR13LLR : native3View.lookup (113,3661,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3661,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13RLL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR13RLL : native3View.lookup (113,3661,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3661,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR13RLR : native3View.lookup (113,3661,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3661,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR13RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR13RRL : native3View.lookup (113,3661,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3661,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

theorem exactR13RRR : native3View.lookup (113,3661,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,3661,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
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

theorem source_R13 : hybridView.lookup (113,3661,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14RL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def boxR14RLL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6727251943384680,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (113,3661,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def boxR15RL : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def boxR15RRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16998104958570488,17338067057741898),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1614540466412324)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,3663,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B112
