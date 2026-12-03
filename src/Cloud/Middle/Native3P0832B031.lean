import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨27516498459025664,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨23908470032190720,[6, 2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨13248633404935168,[3, 4, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7383992141776384,[3, 5, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨27516498459025664,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨23908470032190720,[6, 2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨13248633404935168,[3, 4, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7383992141776384,[3, 5, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (0,1) .done .done) .done) .done))

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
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

theorem source_R00 : hybridView.lookup (832,4078,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨27516498459025664,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨23908470032190720,[6, 2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨13248633404935168,[3, 4, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7383992141776384,[3, 5, 0, 9, 6, 2, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (832,4078,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(346637649849393573,353711887601422013),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨71503030207043840,[2, 1, 3, 8, 5, 0, 6]⟩,.terminal⟩,⟨⟨554563830884096,[6, 2, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (832,4091,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (832,4095,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,4102,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨37943632403493120,[2, 1, 3, 5, 12, 0, 6]⟩,.terminal⟩,⟨⟨33649146033428224,[1, 3, 5, 0, 9, 6, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨464815601006592,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (832,4102,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4102,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(8842797190035550,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,4102,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,4103,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,4104,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (832,4111,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨33370638625410560,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18946039729407744,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13415186619710208,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6325729063399424,[2, 1, 8, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,4117,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨33370638625410560,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18946039729407744,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13415186619710208,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6325729063399424,[2, 1, 8, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨33370638625410560,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18946039729407744,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13415186619710208,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6325729063399424,[2, 1, 8, 4, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (832,4117,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4117,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (832,4117,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,4121,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨7486322476290816,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨46831187335068672,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10207557161027328,[2, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7532527065541120,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (832,4131,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4131,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,4131,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨7486322476290816,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨46831187335068672,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10207557161027328,[2, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7532527065541120,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (832,4131,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4131,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨7486322476290816,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨46831187335068672,[1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10207557161027328,[2, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7532527065541120,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (832,4131,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4131,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,4131,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,4137,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LLL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,4137,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B031
