import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0609B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00LL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨40038165287851776,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21069255354212096,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2287608589044224,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7392955273577728,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1269609533242112,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00LRL : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (609,1347,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1347,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00LRR : native3View.lookup (609,1347,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1347,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨40038165287851776,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21069255354212096,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2287608589044224,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7392955273577728,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1269609533242112,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (609,1347,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01LL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01LLL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR01LLL : native3View.lookup (609,1348,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1348,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01LRL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01LRL : native3View.lookup (609,1348,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1348,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01LRR : native3View.lookup (609,1348,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1348,2,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (609,1348,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1348,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (609,1348,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1348,4,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (609,1348,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨59557172763072768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨7143082439390720,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5357338835464448,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,1768559438007110),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (609,1351,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1351,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,1768559438007110),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (609,1351,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1351,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (609,1351,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨59557172763072768,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨7143082439390720,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5357338835464448,[8, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (609,1351,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1351,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (609,1351,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1351,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR03RRL : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (609,1351,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1351,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (609,1351,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1351,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (609,1351,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(0,3537118876014220),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨48444103938430720,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨23613490099497216,[7, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (609,1354,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨2219202276104960,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34379223807949056,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨25141575001361920,[1, 3, 4, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6412612097075200,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3904980855436800,[8, 5, 12, 0, 9, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done))

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR05R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨2219202276104960,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34379223807949056,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨25141575001361920,[1, 3, 4, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6412612097075200,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3904980855436800,[8, 5, 12, 0, 9, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (609,1357,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR06LRL : native3View.lookup (609,1358,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1358,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (609,1358,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1358,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (609,1358,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (609,1362,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1362,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07LRR : native3View.lookup (609,1362,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1362,1,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)))) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (609,1362,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨28171840882724352,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨36142835278293504,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2160736268225792,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5582181608684288,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨28171840882724352,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨36142835278293504,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2160736268225792,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5582181608684288,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (609,1363,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1363,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨28171840882724352,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨36142835278293504,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2160736268225792,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5582181608684288,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (609,1363,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨28171840882724352,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨36142835278293504,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2160736268225792,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5582181608684288,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨28171840882724352,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨36142835278293504,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨2160736268225792,[3, 4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5582181608684288,[7, 1, 3, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,0) (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done) .done))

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

theorem source_R09 : hybridView.lookup (609,1363,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨26453529553000448,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨27484051087951360,[5, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15691963245917696,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨738976336203776,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨705094831184384,[3, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨983978983670272,[3, 4, 12, 0, 2, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (609,1367,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1367,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨26453529553000448,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨27484051087951360,[5, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15691963245917696,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨738976336203776,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨705094831184384,[3, 5, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨983978983670272,[3, 4, 12, 0, 2, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (609,1367,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (609,1367,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(0,3537118876014220),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(63668139768255964,64847179393594037),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (609,1373,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1373,0,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (609,1373,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(0,3537118876014220),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (609,1383,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1383,0,0),boxR13RRR,exactR13RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (609,1383,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR14RLR : native3View.lookup (609,1391,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1391,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR14RRR : native3View.lookup (609,1391,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1391,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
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

theorem source_R14 : hybridView.lookup (609,1391,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨27069049924570112,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26870537453032704,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18118006660325120,[12, 0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (609,1401,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1401,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨27069049924570112,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26870537453032704,[12, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18118006660325120,[12, 0, 9, 6, 2, 1, 4, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (609,1401,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0609B013
