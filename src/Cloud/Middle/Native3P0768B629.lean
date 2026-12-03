import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B629
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR00LLL : native3View.lookup (768,34480,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34480,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨21374552906042112,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39773314511795712,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10909726620090112,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR00RLL : native3View.lookup (768,34480,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34480,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨21374552906042112,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39773314511795712,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10909726620090112,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR00RRL : native3View.lookup (768,34480,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34480,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨21374552906042112,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39773314511795712,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10909726620090112,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (768,34480,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR01RLL : native3View.lookup (768,34481,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34481,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR01RRL : native3View.lookup (768,34481,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34481,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (768,34481,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def boxR02LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,4421398595017775),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(4421398595017775,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR02LLR : native3View.lookup (768,34485,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34485,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨7316944568702976,[12, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨28075513376447232,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36665136092777728,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34485,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def boxR03LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,6189958033024885),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR03LLL : native3View.lookup (768,34485,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34485,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(6189958033024885,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨7316944568702976,[12, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨28075513376447232,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36665136092777728,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨7316944568702976,[12, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨28075513376447232,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36665136092777728,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34485,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨7316944568702976,[12, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨28075513376447232,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36665136092777728,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10494513031680099,-10225422953944712),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34485,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR05LLL : native3View.lookup (768,34486,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34486,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨39791321326143488,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12057937242853376,[6, 2, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20208335468931072,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨39791321326143488,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12057937242853376,[6, 2, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20208335468931072,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR05RLL : native3View.lookup (768,34486,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34486,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨39791321326143488,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12057937242853376,[6, 2, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20208335468931072,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05RRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR05RRL : native3View.lookup (768,34486,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34486,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨39791321326143488,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12057937242853376,[6, 2, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20208335468931072,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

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

theorem source_R05 : hybridView.lookup (768,34486,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨39791321326143488,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12057937242853376,[6, 2, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20208335468931072,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34486,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨40069385872924928,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15665989375859200,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15976300062656000,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨345918726487808,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (768,34487,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34487,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨40069385872924928,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15665989375859200,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15976300062656000,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨345918726487808,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (768,34487,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34487,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨40069385872924928,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15665989375859200,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15976300062656000,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨345918726487808,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (768,34487,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34487,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07RRL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨40069385872924928,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15665989375859200,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15976300062656000,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨345918726487808,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR07RRR : native3View.lookup (768,34487,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34487,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34487,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨40069385872924928,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15665989375859200,[2, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15976300062656000,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨345918726487808,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR08RLR : native3View.lookup (768,34487,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34487,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,34487,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨24469573327301376,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17351806290599168,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨30236214420027392,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

def boxR09RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (768,34488,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34488,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (768,34488,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34488,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,34488,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34488,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,34488,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34488,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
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

theorem source_R09 : hybridView.lookup (768,34488,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨24469573327301376,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17351806290599168,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨30236214420027392,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR10RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (768,34488,4,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34488,4,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (768,34488,5,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34488,5,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (768,34488,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨54392109427041024,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17665484610886912,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨54392109427041024,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17665484610886912,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR11RLR : native3View.lookup (768,34489,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34489,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨54392109427041024,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17665484610886912,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR11RRR : native3View.lookup (768,34489,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34489,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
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

theorem source_R11 : hybridView.lookup (768,34489,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,5305678314021330),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨54392109427041024,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17665484610886912,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨54392109427041024,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17665484610886912,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (768,34489,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34489,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨54392109427041024,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17665484610886912,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RRR : native3View.lookup (768,34489,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34489,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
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

theorem source_R12 : hybridView.lookup (768,34489,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨32849506872456192,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39208087165471744,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR13RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨32849506872456192,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39208087165471744,[2, 1, 4, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,34493,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34493,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,34493,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨20916810123354112,[6, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27129019576846592,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1392078940453120,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15132753443188992,[2, 1, 11, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨7486931954085120,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (768,34494,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34494,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨20916810123354112,[6, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27129019576846592,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1392078940453120,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15132753443188992,[2, 1, 11, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨7486931954085120,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LRR : native3View.lookup (768,34494,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34494,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨20916810123354112,[6, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27129019576846592,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1392078940453120,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15132753443188992,[2, 1, 11, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨7486931954085120,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR14RLR : native3View.lookup (768,34494,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34494,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨20916810123354112,[6, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27129019576846592,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1392078940453120,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15132753443188992,[2, 1, 11, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨7486931954085120,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14RRR : native3View.lookup (768,34494,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34494,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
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

theorem source_R14 : hybridView.lookup (768,34494,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-9149062643003164),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨20916810123354112,[6, 2, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27129019576846592,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨1392078940453120,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨15132753443188992,[2, 1, 11, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨7486931954085120,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9149062643003164,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (768,34494,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34494,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34494,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B629
