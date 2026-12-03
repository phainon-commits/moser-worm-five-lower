import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B717
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR00RLL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RRL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00RRL : native3View.lookup (768,35700,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35700,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,35700,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (0,0) (.branch (1,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done))) .done) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (768,35700,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35700,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR01RRL : native3View.lookup (768,35700,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35700,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,35700,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨21530016724171264,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15717814343245568,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22118261866858496,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1107892388744448,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨994190876845312,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5392561325129984,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5196856512932864,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,35701,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨21530016724171264,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15717814343245568,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22118261866858496,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1107892388744448,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨994190876845312,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5392561325129984,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5196856512932864,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,35701,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (768,35701,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35701,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨21530016724171264,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15717814343245568,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22118261866858496,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1107892388744448,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨994190876845312,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5392561325129984,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5196856512932864,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,35701,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨21530016724171264,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15717814343245568,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22118261866858496,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1107892388744448,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨994190876845312,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5392561325129984,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5196856512932864,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR05RLL : native3View.lookup (768,35701,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35701,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR05RRL : native3View.lookup (768,35701,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35701,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,35701,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨21530016724171264,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15717814343245568,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22118261866858496,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1107892388744448,[6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨994190876845312,[6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5392561325129984,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5196856512932864,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,35701,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,35703,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,35703,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨24348527266991872,[6, 2, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22033087155418880,[2, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13810311638256128,[2, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11865667977261056,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨24348527266991872,[6, 2, 10, 1, 11, 3, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22033087155418880,[2, 1, 11, 3, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13810311638256128,[2, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11865667977261056,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (768,35703,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨26235274874087424,[2, 1, 11, 3, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4127553755578112,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14471784333304832,[8, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4080835559184640,[2, 1, 3, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18589347625133824,[2, 10, 1, 11, 3, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4552797890639104,[2, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,35705,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (768,35706,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35706,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,35706,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12RLL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (768,35706,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35706,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (768,35706,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35706,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,35706,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (2,1) (.branch (1,3) (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done) .done)) .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done))

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,35706,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨24384243335790080,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19269854958301696,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16769339003380736,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨8271774065042176,[2, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3362382675413248,[2, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R14 : hybridView.lookup (768,35707,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨45296886176987648,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨26760707860940288,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,35710,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35710,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,35710,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B717
