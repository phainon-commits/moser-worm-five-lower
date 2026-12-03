import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (113,591,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,591,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(62489100142917890,63078619955586927),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,591,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63078619955586927,63668139768255964),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(63078619955586927,63668139768255964),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(63078619955586927,63668139768255964),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨26194309811378688,[5, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28522087947637504,[4, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨17341196278911744,[1, 4, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(63078619955586927,63668139768255964),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63078619955586927,63668139768255964),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-7265432098855454),(6799241983428195,8159090380113834),(-11032693187150874,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,592,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (113,610,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,610,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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

theorem source_R02 : hybridView.lookup (113,610,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨12943714262865408,[1, 11, 4, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26592468625895424,[12, 0, 8, 5, 2, 10, 3, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5328069296509696,[4, 0, 9, 8, 5, 2, 10, 1]⟩,.terminal⟩,⟨⟨17423295341613568,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9770046511043840,[10, 11, 4, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,615,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨12943714262865408,[1, 11, 4, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26592468625895424,[12, 0, 8, 5, 2, 10, 3, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5328069296509696,[4, 0, 9, 8, 5, 2, 10, 1]⟩,.terminal⟩,⟨⟨17423295341613568,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9770046511043840,[10, 11, 4, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,615,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨12943714262865408,[1, 11, 4, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26592468625895424,[12, 0, 8, 5, 2, 10, 3, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5328069296509696,[4, 0, 9, 8, 5, 2, 10, 1]⟩,.terminal⟩,⟨⟨17423295341613568,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9770046511043840,[10, 11, 4, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,615,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨12943714262865408,[1, 11, 4, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26592468625895424,[12, 0, 8, 5, 2, 10, 3, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5328069296509696,[4, 0, 9, 8, 5, 2, 10, 1]⟩,.terminal⟩,⟨⟨17423295341613568,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9770046511043840,[10, 11, 4, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,615,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,10878787173485113),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR07LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (113,620,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07LLR : native3View.lookup (113,620,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,620,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (113,620,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR07RLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (113,620,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (113,620,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (113,620,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (113,620,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,620,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,10878787173485113),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR08LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def boxR08LLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (113,620,8,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,8,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]

def boxR08RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (113,620,9,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,9,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (113,620,10,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,620,10,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,620,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,622,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR10LL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (113,622,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,622,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,622,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨29459096621386240,[0, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨25868147781209856,[1, 7, 12, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14061007367942656,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2669342267389184,[4, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(63668139768255964,64847179393594037),(83122293586334172,84006573305337727),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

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

theorem source_R11 : hybridView.lookup (113,622,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LL : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12LLL : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR12LLL : native3View.lookup (113,630,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,630,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-11301783264886261,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 3, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 7, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(10611356628042660,14148475504056880),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,630,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,14148475504056880),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(64847179393594037,66026219018932111),(83122293586334172,84006573305337727),(10611356628042660,14148475504056880),(16998104958570488,17678029156913308),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,630,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨33924932845937152,[1, 3, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16485305347421440,[0, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19181867392993536,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2465488451575808,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨33924932845937152,[1, 3, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16485305347421440,[0, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19181867392993536,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2465488451575808,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (113,633,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,633,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨33924932845937152,[1, 3, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16485305347421440,[0, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19181867392993536,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2465488451575808,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (113,633,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨33924932845937152,[1, 3, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16485305347421440,[0, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19181867392993536,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2465488451575808,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done)) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (113,633,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,633,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(64847179393594037,66026219018932111),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨33924932845937152,[1, 3, 7, 12, 0, 9, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16485305347421440,[0, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19181867392993536,[5, 10, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2465488451575808,[7, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (113,633,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B022
