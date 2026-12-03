import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B125
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,12227,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,12227,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (880,12227,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12227,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,12227,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (880,12227,7,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12227,7,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (880,12227,8,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12227,8,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (1,0) (.branch (2,3) .done .done) .done) .done))) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨9988230427629568,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35375128028409856,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2455495504162048,[6, 2, 7, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9071479398591744,[7, 1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8810568803749376,[12, 0, 9, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 4 10 true (.side 7 true) (.cut 2 6 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4841229881856512,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1515461993528832,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,12227,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (880,12229,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (880,12229,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (880,12229,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (880,12229,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (880,12229,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (880,12229,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,12229,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (880,12229,6,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,6,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (880,12229,7,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,7,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (880,12229,8,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,8,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (880,12229,9,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,9,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (880,12229,10,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,10,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (880,12229,11,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,11,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (880,12229,12,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,12,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (880,12229,13,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,13,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,12229,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (880,12229,14,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,14,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (880,12229,15,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,15,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (880,12229,16,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,16,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,12229,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (880,12229,17,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,17,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (880,12229,18,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,18,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (880,12229,19,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,19,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (880,12229,20,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,20,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (880,12229,21,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12229,21,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,12229,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (880,12232,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (880,12232,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (880,12232,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (880,12232,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (880,12232,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (880,12232,4,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,4,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (880,12232,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (880,12232,6,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,6,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (880,12232,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (880,12232,7,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,7,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (880,12232,8,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,8,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (880,12232,9,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,9,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (880,12232,10,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,10,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (880,12232,11,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,11,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (880,12232,12,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,12,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (880,12232,13,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,13,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (880,12232,14,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,14,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (880,12232,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (880,12232,15,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,15,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (880,12232,16,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,16,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (880,12232,17,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,17,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (880,12232,18,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,18,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (880,12232,19,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,19,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (880,12232,20,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,20,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (880,12232,21,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,21,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (880,12232,22,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,22,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (880,12232,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (880,12232,23,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,23,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (880,12232,24,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,24,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (880,12232,25,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,25,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (880,12232,26,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,26,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (880,12232,27,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,27,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (880,12232,28,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,28,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (880,12232,29,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,29,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (880,12232,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (880,12232,30,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,30,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (880,12232,31,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,31,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (880,12232,32,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,32,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (880,12232,33,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,33,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (880,12232,34,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,34,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (880,12232,35,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,35,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (880,12232,36,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,36,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (880,12232,37,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12232,37,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,12232,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (880,12233,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (880,12233,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (880,12233,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (880,12233,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,12233,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (880,12233,4,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,4,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (880,12233,5,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,5,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (880,12233,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-10763603109415486,-10225422953944712),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (880,12233,7,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,12233,7,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,12233,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B125
