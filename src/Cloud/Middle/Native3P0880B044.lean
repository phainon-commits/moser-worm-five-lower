import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (880,8704,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8704,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,8704,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (880,8705,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8705,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,8705,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,8705,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR03LLR : native3View.lookup (880,8705,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8705,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,8705,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR04LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR04LLR : native3View.lookup (880,8705,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8705,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,8705,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (880,8705,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8705,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨28709647342440448,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6397997027099136,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨15411801787401216,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨9638842145645312,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11899305735341824,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,8705,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨30583375909972736,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16644831086498816,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15130914091854336,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9698472949602048,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,3) .done .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,8709,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨30583375909972736,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16644831086498816,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15130914091854336,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9698472949602048,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨30583375909972736,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16644831086498816,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15130914091854336,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9698472949602048,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨30583375909972736,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16644831086498816,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15130914091854336,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9698472949602048,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨30583375909972736,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨16644831086498816,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15130914091854336,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9698472949602048,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) .done .done))) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,8709,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))))

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (880,8714,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8714,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (880,8714,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8714,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (880,8714,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8714,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,8714,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨48573075982800640,[6, 2, 7, 10, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨23484518055127296,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨48573075982800640,[6, 2, 7, 10, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨23484518055127296,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,7479166181771014),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨48573075982800640,[6, 2, 7, 10, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨23484518055127296,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8341792409797002),(7479166181771014,8159090380113834),(-10225422953944712,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨48573075982800640,[6, 2, 7, 10, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨23484518055127296,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,8715,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (880,8720,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8720,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (880,8720,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(5439393586742556,6799241983428195),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(5439393586742556,6799241983428195),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨41309697855483392,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨13183824025935104,[6, 2, 10, 1, 3, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨17564072156509440,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(5439393586742556,6799241983428195),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(5439393586742556,6119317785085375),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨41309697855483392,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨13183824025935104,[6, 2, 10, 1, 3, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨17564072156509440,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6119317785085375,6799241983428195),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6119317785085375,6799241983428195),(-9956332876209325,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (880,8723,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8723,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-8610882487532389,-8341792409797002),(6119317785085375,6799241983428195),(-9956332876209325,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨41309697855483392,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨13183824025935104,[6, 2, 10, 1, 3, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨17564072156509440,[3, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,8723,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨18430768646231296,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨7704959149326080,[3, 4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨43791322205839360,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨2130544036531200,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨18430768646231296,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨7704959149326080,[3, 4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨43791322205839360,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨2130544036531200,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (880,8727,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8727,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8341792409797002),(6799241983428195,8159090380113834),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨18430768646231296,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨7704959149326080,[3, 4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨43791322205839360,[6, 2, 7, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨2130544036531200,[6, 2, 7, 10, 1, 3, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,8727,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨13466992560785408,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10306876756677888,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7501671135897344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨21734338913812224,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨786478382812672,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17131939627118080,[10, 11, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1129296660824320,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (880,8729,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR13LRL : native3View.lookup (880,8729,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (880,8729,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨13466992560785408,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10306876756677888,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7501671135897344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨21734338913812224,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨786478382812672,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17131939627118080,[10, 11, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1129296660824320,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (880,8729,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨13466992560785408,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10306876756677888,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7501671135897344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨21734338913812224,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨786478382812672,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17131939627118080,[10, 11, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1129296660824320,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (0,3) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (880,8729,4,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,4,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,8729,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR14LLL : native3View.lookup (880,8729,5,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,5,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨13466992560785408,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10306876756677888,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7501671135897344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨21734338913812224,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨786478382812672,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17131939627118080,[10, 11, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1129296660824320,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done))

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR14LRL : native3View.lookup (880,8729,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (880,8729,7,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,7,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨13466992560785408,[7, 1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10306876756677888,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7501671135897344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨21734338913812224,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨786478382812672,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17131939627118080,[10, 11, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1129296660824320,[11, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

theorem exactR14RRL : native3View.lookup (880,8729,8,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,8,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (880,8729,9,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,8729,9,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,8729,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨34065604309356544,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31425980684211712,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5038994093013760,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨1527014951345920,[0, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,8730,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B044
