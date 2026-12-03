import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR00LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (382,191,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,191,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (382,191,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,191,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨26004226622268416,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩,⟨⟨34988473827992832,[0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨11064893587666688,[3, 1, 4, 7, 0, 8]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(6799241983428195,8159090380113834),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,191,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR01LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (382,212,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,212,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨22178916792408832,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨49878677245519104,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨22178916792408832,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨49878677245519104,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR01RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (382,212,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,212,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨22178916792408832,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨49878677245519104,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨22178916792408832,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨49878677245519104,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,212,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨4695066188479232,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10385669304829440,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1973229823720704,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41619144887416832,[6, 4, 7, 0, 8, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1554362448992768,[3, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨8845479147078656,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨2984642237410304,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

theorem exactR02RLL : native3View.lookup (382,214,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,214,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨4695066188479232,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10385669304829440,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1973229823720704,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41619144887416832,[6, 4, 7, 0, 8, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1554362448992768,[3, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨8845479147078656,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨2984642237410304,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨4695066188479232,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10385669304829440,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1973229823720704,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41619144887416832,[6, 4, 7, 0, 8, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1554362448992768,[3, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨8845479147078656,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨2984642237410304,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,214,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨57779813612494848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨14277780425433088,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (382,215,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,215,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (382,215,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,215,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨57779813612494848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨14277780425433088,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (382,215,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨57779813612494848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨14277780425433088,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (382,215,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,215,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨57779813612494848,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨14277780425433088,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (382,215,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR05LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨50894714337825536,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13363379194996224,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7799500505106176,[0, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (382,223,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,223,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨50894714337825536,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13363379194996224,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7799500505106176,[0, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done .done) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 3 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,223,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨50894714337825536,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13363379194996224,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7799500505106176,[0, 8, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (382,223,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,223,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (382,223,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (382,224,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,224,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (382,224,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,224,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,224,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨53378710182799616,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨17717503075781376,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨961380779346944,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (382,224,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,224,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (382,224,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (382,228,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,228,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (382,228,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,228,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,228,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10LRL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (382,228,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,228,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,228,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (382,228,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,228,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,228,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (382,229,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,229,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,229,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,239,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR14LRL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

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

def boxR14R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨33399382552459008,[8, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨451388024914944,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨38206823460553984,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,248,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def boxR15LL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR15LLL : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(0,5439393586742556),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨33399382552459008,[8, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨451388024914944,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨38206823460553984,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,248,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B003
