import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B182
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 3, 12]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00LRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (880,20548,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20548,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,20548,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,20548,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02LLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (880,20548,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20548,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02LRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(74279496396298625,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(16318180760227669,16998104958570488),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨49594358418385408,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨8808319792335104,[2, 7, 3, 8, 4, 0]⟩,.terminal⟩,⟨⟨13654915827207424,[0, 2, 7, 3, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,20548,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨69778261527023360,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2279332510904576,[5, 0, 6, 2, 7, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (880,20555,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20555,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR03RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (880,20555,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20555,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,20555,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨69778261527023360,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2279332510904576,[5, 0, 6, 2, 7, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (880,20555,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20555,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (880,20555,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20555,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,20555,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (880,20564,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨55833331440792064,[7, 1, 8, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15639860573365760,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨584402023770112,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (880,20564,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (880,20564,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (880,20564,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,20564,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (880,20564,7,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,7,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨55833331440792064,[7, 1, 8, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15639860573365760,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨584402023770112,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (880,20564,8,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,8,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (880,20564,9,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,9,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (880,20564,10,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,10,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨55833331440792064,[7, 1, 8, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15639860573365760,[4, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨584402023770112,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (880,20564,11,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,11,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (880,20564,12,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20564,12,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,20564,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR07LLL : native3View.lookup (880,20608,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20608,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(19037877553598947,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR07RLL : native3View.lookup (880,20608,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20608,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,20608,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR08LLL : native3View.lookup (880,20608,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20608,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(19037877553598947,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR08RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR08RLL : native3View.lookup (880,20608,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20608,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,20608,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨37821327991823104,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨29873272590524672,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨4362993455580160,[0, 2, 3, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(0,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨37821327991823104,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨29873272590524672,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨4362993455580160,[0, 2, 3, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,20617,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨55157858062280192,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨16899735975647744,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR10RLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (880,20621,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20621,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,20621,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨55157858062280192,[2, 10, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨16899735975647744,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR11RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR11RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (880,20621,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20621,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,-3229080932824647),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,20621,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (880,20672,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20672,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (880,20672,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20672,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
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

theorem source_R12 : hybridView.lookup (880,20672,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,20672,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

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

theorem source_R14 : hybridView.lookup (880,20675,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,20675,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B182
