import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0364B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (364,1041,6,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1041,6,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (364,1041,7,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1041,7,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (364,1041,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (364,1042,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RLL : native3View.lookup (364,1042,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1042,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (364,1042,4,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1042,4,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (364,1042,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1042,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (364,1042,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1042,6,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (364,1042,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRL : native3View.lookup (364,1042,8,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1042,8,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (364,1042,9,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1042,9,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (364,1042,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LLL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04LRL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 4 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done))) .done))

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (364,1043,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1043,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (364,1043,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05LLL : native3View.lookup (364,1043,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1043,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (364,1043,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1043,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05LRL : native3View.lookup (364,1043,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1043,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (364,1043,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1043,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05RLL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (364,1043,5,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1043,5,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05RRL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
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

theorem source_R05 : hybridView.lookup (364,1043,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done))))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (364,1059,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07L : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07LRL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (364,1059,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1059,0,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,3537118876014220),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (364,1059,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08LLL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR08LLL : native3View.lookup (364,1067,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1067,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR08RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 3, 1, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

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

theorem source_R08 : hybridView.lookup (364,1067,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (364,1067,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RLL : native3View.lookup (364,1074,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1074,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RLR : native3View.lookup (364,1074,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1074,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (364,1074,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1074,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (364,1074,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1074,3,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (364,1074,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11LLL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR11LLL : native3View.lookup (364,1074,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1074,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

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

def boxR11R : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RLL : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (364,1074,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))) .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (364,1082,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (364,1118,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(0,4305441243766194),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 5, 3, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (364,1118,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR15L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(0,4305441243766194),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR15RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def boxR15RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

theorem exactR15RLL : native3View.lookup (364,1118,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(364,1118,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (364,1118,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0364B007
