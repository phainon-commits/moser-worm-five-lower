import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B621
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨34698832351761920,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4361148421462528,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7134532839748096,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨353409418635264,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18656512449419008,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6853158556901120,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done .done)))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,34257,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨34698832351761920,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4361148421462528,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7134532839748096,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨353409418635264,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18656512449419008,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6853158556901120,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,34257,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨34698832351761920,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4361148421462528,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7134532839748096,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨353409418635264,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18656512449419008,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6853158556901120,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34257,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨34698832351761920,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4361148421462528,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7134532839748096,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨353409418635264,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18656512449419008,[6, 2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6853158556901120,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34257,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨39385459388755200,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9755546883963392,[2, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6952593750681344,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨568492951608576,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3676609998390528,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10069796917102080,[6, 2, 7, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1649094147426816,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34260,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨39385459388755200,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9755546883963392,[2, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6952593750681344,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨568492951608576,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3676609998390528,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10069796917102080,[6, 2, 7, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1649094147426816,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34260,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨39385459388755200,[6, 2, 7, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9755546883963392,[2, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6952593750681344,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨568492951608576,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3676609998390528,[2, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10069796917102080,[6, 2, 7, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1649094147426816,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34260,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨42608075503986176,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14590095259352320,[6, 2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨13136267283498496,[3, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1723155991090944,[9, 6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,0) .done .done) .done)))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR07RLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨42608075503986176,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14590095259352320,[6, 2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨13136267283498496,[3, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1723155991090944,[9, 6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12238635570170754,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨42608075503986176,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14590095259352320,[6, 2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 3 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨13136267283498496,[3, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1723155991090944,[9, 6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) (.branch (2,2) (.branch (1,2) .done .done) .done) .done))) .done) .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34262,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,34272,3,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34272,3,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,34272,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34272,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (768,34272,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34272,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (768,34272,6,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34272,6,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-11839963420357035,-11301783264886261),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,34272,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34272,7,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,34272,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,34280,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,34280,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34280,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,34280,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,34282,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨59733530353514240,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨12324063684413696,[0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34285,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (768,34290,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34290,4,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,34290,5,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34290,5,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,34290,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (768,34290,6,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34290,6,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (768,34290,7,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34290,7,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (768,34290,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34290,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,34290,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34290,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,34290,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR15LLL : native3View.lookup (768,34295,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34295,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (768,34295,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34295,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (768,34295,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34295,2,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-9687242798473938),(-11558711371827934,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨10700822896986880,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨18014589204758016,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨16943546765831424,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨13351749720681216,[2, 1, 11, 4, 0, 6]⟩,.terminal⟩,⟨⟨13046885449670400,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34295,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B621
